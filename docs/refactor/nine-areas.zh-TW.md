# Popov 九類來源拆分

這一輪只做來源結構 refactor；Lean 建置與版本 bump 均未執行。
數學宣告的 namespace 保留，僅調整 import 的模組路徑。3,155 個選定來源移到 VOA/Maintained，舊路徑是自動產生的 compatibility imports，沒有新增數學內容。

| 類別 | 目錄／入口 | 原始來源模組 |
| --- | --- | ---: |
| 01 一般基礎：Core、Foundations、commutative／filtered | VOA/Maintained/Foundations；VOA.Maintained.Foundations | 358 |
| 02 weak／admissible／ordinary module theory | VOA/Maintained/Modules；VOA.Maintained.Modules | 68 |
| 03 Zhu 代數、表示、提升與對應 | VOA/Maintained/Zhu；VOA.Maintained.Zhu | 314 |
| 04 restricted dual、contragredient 與 self-duality | VOA/Maintained/Contragredient；VOA.Maintained.Contragredient | 13 |
| 05 真正的 FHL intertwining operators 與 fusion | VOA/Maintained/Intertwining；VOA.Maintained.Intertwining | 43 |
| 06 generalized／log modules、C₁／C₂、finite length／covers | VOA/Maintained/Logarithmic；VOA.Maintained.Logarithmic | 11 |
| 07 P(z)、tensor category、braiding／rigidity／VTC | VOA/Maintained/TensorCategories；VOA.Maintained.TensorCategories | 488 |
| 08 characters、modular data、模形式與解析工具 | VOA/Maintained/Characters；VOA.Maintained.Characters | 293 |
| 09 一般 affine／lattice 等構造與標準例子 | VOA/Maintained/Examples；VOA.Maintained.Examples | 1567 |

整體入口：VOA.Maintained。舊 import paths 的總入口是 VOA.Compatibility，由 manifest 自動產生；原 VOA umbrella 會引入它，以保留完整的 repository wiring。各類下面保留原始子目錄，避免同名檔案碰撞。

## 依賴邊界

選定來源共 3,155；目前仍需要九類以外的 1,405 個原始來源，完整依賴閉包共 4,560 個原始數學來源。
maintenance/nine-areas-boundaries.json 記錄直接邊界、跨類 edges、所有額外來源與精確閉包檔案。
這些額外來源混合一般工具與特定應用；下一階段逐一抽出通用 helpers，不能直接以 Classification／Moonshine／Audit 目錄名刪除。
Geometric 目前含 design sketches，完整 VTC 不因此成為已證明的理論。

## 檢查

```sh
python3 scripts/maintenance/nine_areas.py check --verify-refactor
python3 scripts/check_repository.py
```

第一個檢查來源與 import 的結構，並以反向改名後的 SHA-256 確認數學內容原封不動。第二個沿用原本 repository 的 wiring／forbidden-token／axiom 檢查；唯一修改是把同一個 allowed axiom source 的路徑移到新位置。
沒有執行 Lean，這些靜態檢查不等於編譯或公理 audit 通過。

## 在 OD 取出來源

```sh
python3 scripts/maintenance/nine_areas.py export --mode sources --output /tmp/popov-nine-sources.tar.gz
python3 scripts/maintenance/nine_areas.py export --mode closure --output /tmp/popov-nine-current-closure.tar.gz
```

sources 模式取出九類本體及入口，尚未閉合外部來源依賴。closure 模式另含目前必要的外部來源與薄入口；不含 .git、SDK、Mathlib source、.lake、olean 或 build logs。兩種模式都會生成 EXPORT.json 與逐檔雜湊，並讀回 archive 檢查。
請透過 OD 官方 compute 入口執行上述 Python；不要在本機計算，也不要用短 connect 入口代替 compute。

## 維護

直接修改 VOA/Maintained 下的 canonical sources；舊路徑的薄入口由 manifest 定義，無須手動維護。新增／移除來源時請同步更新 manifest 與相應類別入口。匯出工具會重算當前 import 閉包，不直接採用過期邊界清單。一般持續檢查省略 --verify-refactor；該選项是此結構改動的數學內容一致性證書，日後正常修證明會改變 baseline hash。
Lake 預設 target 為 VOAMaintained（九類總入口 VOA.Maintained）。每類都有獨立 target，例如 lake build VOACharacters、lake build VOAZhu；它們包含該類必要的來源依賴。完整舊 umbrella 可用 lake build +VOA。本輪只驗證 Lake 配置載入，未建置 VOA 來源。

