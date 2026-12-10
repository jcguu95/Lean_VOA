# Popov 九類來源 refactor

九類主來源 3,155 個，加上它們所需的 1,405 個支持模組，共 4,560 個原始數學來源。全部放在 VOA/Maintained 的九個主題目錄，九類自身不再 import 其他 VOA 原始碼目錄。
這輪只調整路徑與 import；反向還原 import 後，全部 4,560 個來源的 SHA-256 與搬移前一致。原本的公用 namespace 保留。VOA 來源未建置；這不是數學定理的重新驗證。

| 類別 | target | 主來源 | 支持來源 |
| --- | --- | ---: | ---: |
| 01 Foundations | VOAFoundations | 358 | 1394 |
| 02 Modules | VOAModules | 68 | 0 |
| 03 Zhu | VOAZhu | 314 | 0 |
| 04 Contragredient | VOAContragredient | 13 | 0 |
| 05 Intertwining | VOAIntertwining | 43 | 0 |
| 06 Logarithmic | VOALogarithmic | 11 | 0 |
| 07 TensorCategories | VOATensorCategories | 488 | 11 |
| 08 Characters | VOACharacters | 293 | 0 |
| 09 Examples | VOAExamples | 1567 | 0 |

預設 target：VOAMaintained；總入口：VOA.Maintained。單類 target 只透過該類主入口載入實際所需模組，不會 blanket import Dependencies 目錄。
支持碼置於 Dependencies 子目錄；僅被一類使用時放該類，共用支持碼存放於 Foundations.Dependencies。這是檔案所有權的安排，不是把所有支持定理歸類為低階 foundations。來源、使用類別與原始路徑均記錄在 maintenance/nine-areas.json。
舊路徑使用自動產生的薄入口；VOA.Compatibility 將它們接回完整原 repository。維護正式來源使用九類目錄，薄入口不需手動維護。

## 檢查

```sh
python3 scripts/maintenance/nine_areas.py check --verify-refactor
python3 scripts/check_repository.py
```

--verify-refactor 是此遷移的來源內容一致性核對。日後正常修改證明時可省略；新增／移除來源需同步更新 manifest 與主入口。

## 取出九類

```sh
python3 scripts/maintenance/nine_areas.py export --mode sources --output /tmp/popov-nine-sources.tar.gz
python3 scripts/maintenance/nine_areas.py export --mode closure --output /tmp/popov-nine-with-legacy-imports.tar.gz
```

兩種匯出均含完整的九類及必要支持碼，對自身 VOA imports 閉合。sources 模式只含正式九類來源；closure 模式另帶舊 import 薄入口。均不包含 .git、.lake、SDK、Mathlib source/cache、olean 或 build logs。EXPORT.json 保存逐檔 SHA-256；archive 會讀回核對。
請透過 OD 官方 compute 執行 Python。Lean／Mathlib 版本保持原專案 pin；使用者仍需提供所 pin 的 Mathlib 依賴。

完整舊 repository 可使用 lake build +VOA；預設建置為九類。Geometric 的既有 design sketches 仍是 sketches，本次沒有補出完整 VTC。
