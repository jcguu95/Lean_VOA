#!/usr/bin/env python3
"""Check and export the nine maintained areas, including their supporting sources."""
from pathlib import Path
import argparse,hashlib,json,re,runpy,tarfile,io
ROOT=Path(__file__).resolve().parents[2]
def load():return json.loads((ROOT/"maintenance/nine-areas.json").read_text())
def alias(n):return "import "+n+"\n\n/-! Generated compatibility import. The maintained source is in VOA/Maintained. -/\n"
def lexer():return runpy.run_path(str(ROOT/"scripts/check_repository.py"),run_name="nine_area_lexer")["mask_comments_and_literals"]
def import_spans(text,mask):
 out=[]
 for m in re.finditer(r"(?m)^[ \t]*(?:(?:public|private)[ \t]+)?import[ \t]+([^\n]*)",mask(text)):
  for t in re.finditer(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*",m.group(1)):
   out.append((m.start(1)+t.start(),m.start(1)+t.end(),t.group()))
 return out
def mpath(n):return Path(*n.split(".")).with_suffix(".lean")
def check(identity=False):
 m=load();records=m["records"]+m["support_records"];mask=lexer()
 assert len(m["records"])==3155 and len(m["support_records"])==1405 and len(records)==4560
 reverse={r["module"]:r["original_module"] for r in records};assert len(reverse)==4560
 expected={r["module"] for r in records}|{a["entry_module"] for a in m["areas"]}|{"VOA.Maintained"}
 graph={}
 for n in expected:
  text=(ROOT/mpath(n)).read_text();imports=[d for _,_,d in import_spans(text,mask)]
  graph[n]=[d for d in imports if d=="VOA" or d.startswith("VOA.")]
  assert all(d in expected for d in graph[n]),(n,graph[n])
 for r in records:
  assert (ROOT/r["original_path"]).read_text()==alias(r["module"]),r["original_path"]
  if identity:
   text=(ROOT/r["path"]).read_text()
   for a,z,n in reversed(import_spans(text,mask)):
    if n in reverse:text=text[:a]+reverse[n]+text[z:]
   assert hashlib.sha256(text.encode()).hexdigest()==r["original_sha256"],r["module"]
 for a in m["areas"]:
  imports=[d for _,_,d in import_spans((ROOT/mpath(a["entry_module"])).read_text(),mask)]
  assert imports==sorted(r["module"] for r in m["records"] if r["area"]==a["id"]),a["id"]
 compat=[d for _,_,d in import_spans((ROOT/"VOA/Compatibility.lean").read_text(),mask)]
 assert compat==sorted(reverse.values())
 seen=set();todo=["VOA.Maintained"]
 while todo:
  n=todo.pop()
  if n in seen:continue
  seen.add(n);todo.extend(graph[n])
 assert seen==expected,(len(seen),len(expected))
 state={}
 def visit(n):
  if state.get(n)==1:raise RuntimeError("Import cycle: "+n)
  if state.get(n)==2:return
  state[n]=1
  for d in graph[n]:visit(d)
  state[n]=2
 for n in graph:visit(n)
 return {"selected_sources":3155,"supporting_sources":1405,"total_original_sources":4560,"areas":9,"own_source_dependency_closed":True,"all_content_roundtrip":identity,"VOA_build":"UNRUN"}
def export(output,mode):
 m=load();mask=lexer();records=m["records"]+m["support_records"]
 dest=Path(output).resolve()
 if dest.exists():raise RuntimeError("Output already exists: "+str(dest))
 paths={r["path"] for r in records}|{mpath(a["entry_module"]).as_posix() for a in m["areas"]}|{"VOA/Maintained.lean"}
 if mode=="closure":
  paths|={r["original_path"] for r in records}|{"VOA/Compatibility.lean"}
 paths|={"LICENSE","maintenance/nine-areas.json","maintenance/nine-areas-boundaries.json","lean-toolchain","lake-manifest.json","lakefile.lean","scripts/check_repository.py","scripts/maintenance/nine_areas.py","docs/refactor/nine-areas.zh-TW.md"}
 bodies={p:(ROOT/p).read_bytes() for p in sorted(paths)}
 umbrella="import VOA.Maintained"+chr(10)
 if mode=="closure":umbrella+="import VOA.Compatibility"+chr(10)
 bodies["VOA.lean"]=umbrella.encode()
 own={".".join(Path(p).with_suffix("").parts) for p in bodies if p.endswith(".lean") and (p=="VOA.lean" or p.startswith("VOA/"))}
 graph={}
 for p,body in bodies.items():
  if p.endswith(".lean") and (p=="VOA.lean" or p.startswith("VOA/")):
   n=".".join(Path(p).with_suffix("").parts)
   deps=[d for _,_,d in import_spans(body.decode(),mask) if d=="VOA" or d.startswith("VOA.")]
   assert all(d in own for d in deps),("Archive import missing",p,deps)
   graph[n]=deps
 seen=set();todo=["VOA"]
 while todo:
  n=todo.pop()
  if n in seen:continue
  seen.add(n);todo.extend(graph[n])
 assert seen==own,("Unreachable archive sources",len(own-seen))
 info={"mode":mode,"selected_sources":3155,"supporting_sources":1405,"original_source_closure_modules":4560,"dependency_closed":True,"outside_voa_sources_required":0,"legacy_import_shims_included":mode=="closure","VOA_build":"UNRUN","sha256_by_path":{p:hashlib.sha256(b).hexdigest() for p,b in bodies.items()}}
 bodies["EXPORT.json"]=(json.dumps(info,ensure_ascii=False,indent=2)+"\n").encode()
 dest.parent.mkdir(parents=True,exist_ok=True)
 with tarfile.open(dest,"w:gz") as archive:
  for p,body in sorted(bodies.items()):
   entry=tarfile.TarInfo("popov-nine-areas/"+p);entry.size=len(body);entry.mode=0o644;entry.mtime=0
   archive.addfile(entry,io.BytesIO(body))
 with tarfile.open(dest,"r:gz") as archive:
  for p,body in bodies.items():assert archive.extractfile("popov-nine-areas/"+p).read()==body,p
 return {"output":str(dest),"mode":mode,"dependency_closed":True,"selected_sources":3155,"supporting_sources":1405,"outside_voa_sources_required":0,"files":len(bodies),"sha256":hashlib.sha256(dest.read_bytes()).hexdigest(),"VOA_build":"UNRUN"}
def main():
 p=argparse.ArgumentParser(description=__doc__);sub=p.add_subparsers(dest="command",required=True)
 c=sub.add_parser("check");c.add_argument("--verify-refactor",action="store_true")
 e=sub.add_parser("export");e.add_argument("--mode",choices=["sources","closure"],required=True);e.add_argument("--output",required=True)
 a=p.parse_args();result=check(a.verify_refactor) if a.command=="check" else export(a.output,a.mode)
 print(json.dumps(result,ensure_ascii=False,indent=2))
if __name__=="__main__":main()
