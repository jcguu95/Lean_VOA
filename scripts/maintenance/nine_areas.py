#!/usr/bin/env python3
"""Inspect or export the nine maintained source areas; never invokes Lean."""
from pathlib import Path
import argparse, hashlib, json, re, runpy, sys, tarfile, io
ROOT=Path(__file__).resolve().parents[2]
MANIFEST=ROOT/"maintenance/nine-areas.json"
BOUNDARY=ROOT/"maintenance/nine-areas-boundaries.json"
def load():return json.loads(MANIFEST.read_text()),json.loads(BOUNDARY.read_text())
def alias(n):return "import "+n+"\n\n/-! Generated compatibility import. The maintained source is in VOA/Maintained. -/\n"
def lexer():
    return runpy.run_path(str(ROOT/"scripts/check_repository.py"),run_name="nine_area_lexer")["mask_comments_and_literals"]
def import_spans(text,mask):
    blank=mask(text);out=[]
    for m in re.finditer(r"(?m)^[ \t]*(?:(?:public|private)[ \t]+)?import[ \t]+([^\n]*)",blank):
        for t in re.finditer(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*",m.group(1)):
            out.append((m.start(1)+t.start(),m.start(1)+t.end(),t.group()))
    return out
def check(identity=False):
    m,b=load();records=m["records"];mask=lexer()
    assert len(records)==3155
    assert len({r["module"] for r in records})==3155
    assert {r["area"] for r in records}=={f"{i:02}" for i in range(1,10)}
    reverse={r["module"]:r["original_module"] for r in records}
    original_names=set(reverse.values())
    for r in records:
        path=ROOT/r["path"];text=path.read_text()
        assert r["path"].startswith("VOA/Maintained/"),r["path"]
        assert (ROOT/r["original_path"]).read_text()==alias(r["module"]),r["original_path"]
        found=import_spans(text,mask)
        assert not any(n in original_names for _,_,n in found),r["module"]
        if identity:
            for a,z,n in reversed(found):
                if n in reverse:text=text[:a]+reverse[n]+text[z:]
            assert hashlib.sha256(text.encode()).hexdigest()==r["original_sha256"],r["module"]
    for area in m["areas"]:
        entry=ROOT/Path(*area["entry_module"].split(".")).with_suffix(".lean")
        actual=[n for _,_,n in import_spans(entry.read_text(),mask)]
        expected=sorted(r["module"] for r in records if r["area"]==area["id"])
        assert actual==expected,area["id"]
    compat=m.get("compatibility_entry_module")
    if compat:
        path=ROOT/Path(*compat.split(".")).with_suffix(".lean")
        actual=[n for _,_,n in import_spans(path.read_text(),mask)]
        assert actual==sorted(r["original_module"] for r in records),"compatibility umbrella"
    assert b["outside_nine_source_dependencies"]==1405
    for path in b["closure_files"]:assert (ROOT/path).is_file(),path
    return {"selected_original_sources":len(records),"areas":9,"mathematical_content_roundtrip":identity,"outside_nine_sources":1405,"Lean":"UNRUN"}
def export(output,mode):
    m,b=load();dest=Path(output).resolve()
    if dest.exists():raise RuntimeError("Output already exists: "+str(dest))
    selected={r["path"] for r in m["records"]}
    entries={str(Path(*a["entry_module"].split(".")).with_suffix(".lean")) for a in m["areas"]}
    selected|=entries|{"VOA/Maintained.lean"}
    mask=lexer()
    live_files=set();live_modules=set();todo=["VOA.Maintained"]
    while todo:
        n=todo.pop()
        if n in live_modules:continue
        p=Path(*n.split(".")).with_suffix(".lean")
        path=ROOT/p
        if not path.is_file():raise RuntimeError("Missing internal import: "+n)
        live_modules.add(n);live_files.add(p.as_posix())
        for _,_,d in import_spans(path.read_text(),mask):
            if d=="VOA" or d.startswith("VOA."):todo.append(d)
    original_names={r["original_module"] for r in m["records"]}
    reverse={r["module"]:r["original_module"] for r in m["records"]}
    entry_names={a["entry_module"] for a in m["areas"]}|{"VOA.Maintained"}
    origins={reverse.get(n,n) for n in live_modules-entry_names}
    outside_count=len(origins-original_names)
    paths=live_files if mode=="closure" else selected
    if mode=="closure":
        paths|={r["original_path"] for r in m["records"]}
        if m.get("compatibility_entry_module"):
            paths.add(Path(*m["compatibility_entry_module"].split(".")).with_suffix(".lean").as_posix())
    paths|={"maintenance/nine-areas.json","maintenance/nine-areas-boundaries.json"}
    paths|={"lean-toolchain","lake-manifest.json","scripts/check_repository.py","scripts/maintenance/nine_areas.py","docs/refactor/nine-areas.zh-TW.md"}
    bodies={p:(ROOT/p).read_bytes() for p in sorted(paths)}
    umbrella="import VOA.Maintained"+chr(10)
    if mode=="closure":
        if m.get("compatibility_entry_module"):
            umbrella+="import "+m["compatibility_entry_module"]+chr(10)
        else:
            umbrella+="".join("import "+r["original_module"]+chr(10) for r in m["records"])
    bodies["VOA.lean"]=umbrella.encode()
    bodies["lakefile.lean"]=(ROOT/"lakefile.lean").read_bytes()
    export_report={"mode":mode,"selected_sources":3155,"outside_sources_included":outside_count if mode=="closure" else 0,"original_source_closure_modules":len(origins),"dependency_closed":mode=="closure","Lean":"UNRUN","files":len(bodies),"sha256_by_path":{p:hashlib.sha256(body).hexdigest() for p,body in bodies.items()}}
    if mode=="closure":
        own_modules={".".join(Path(p).with_suffix("").parts) for p in bodies if p.endswith(".lean") and (p=="VOA.lean" or p.startswith("VOA/"))}
        for p,body in bodies.items():
            if p.endswith(".lean") and (p=="VOA.lean" or p.startswith("VOA/")):
                for _,_,n in import_spans(body.decode(),mask):
                    if n=="VOA" or n.startswith("VOA."):
                        assert n in own_modules,("Archive import missing",p,n)
    bodies["EXPORT.json"]=(json.dumps(export_report,ensure_ascii=False,indent=2)+"\n").encode()
    dest.parent.mkdir(parents=True,exist_ok=True)
    with tarfile.open(dest,"w:gz") as archive:
        for p,body in sorted(bodies.items()):
            info=tarfile.TarInfo("popov-nine-areas/"+p);info.size=len(body);info.mode=0o644;info.mtime=0
            archive.addfile(info,io.BytesIO(body))
    with tarfile.open(dest,"r:gz") as archive:
        for p,body in bodies.items():
            assert archive.extractfile("popov-nine-areas/"+p).read()==body,p
    return {"output":str(dest),"mode":mode,"files":len(bodies),"sha256":hashlib.sha256(dest.read_bytes()).hexdigest(),"outside_sources_included":export_report["outside_sources_included"],"Lean":"UNRUN"}
def main():
    p=argparse.ArgumentParser(description=__doc__);sub=p.add_subparsers(dest="command",required=True)
    c=sub.add_parser("check");c.add_argument("--verify-refactor",action="store_true")
    e=sub.add_parser("export");e.add_argument("--mode",choices=["sources","closure"],required=True);e.add_argument("--output",required=True)
    args=p.parse_args()
    result=check(args.verify_refactor) if args.command=="check" else export(args.output,args.mode)
    print(json.dumps(result,ensure_ascii=False,indent=2))
if __name__=="__main__":main()
