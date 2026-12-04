/-
# 公理稽核（CI 用）

對 `Minilib` 命名空間下**每一個**常數（定理、定義、實例、結構、公理）計算公理依賴；
出現 `sorryAx` 或白名單以外的公理即報錯（CI 失敗）。

執行：`lake env lean scripts/AxiomAudit.lean`
-/
import Lean
import Minilib

open Lean Elab Command

/-- 允許的公理：Lean 標準三條＋本庫四條。 -/
def allowedAxioms : List Name :=
  [``propext, ``Quot.sound, ``Classical.choice,
   `Minilib.em, `Minilib.Real, `Minilib.instLinearOrderedFieldReal, `Minilib.completeness]

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut thms := 0
  let mut others := 0
  let mut bad : Array (Name × Name) := #[]
  let mut usesCompleteness : Array Name := #[]
  -- map₁：匯入的常數；map₂：本檔新增的常數（供測試用）
  for (name, info) in env.constants.map₁.toList ++ env.constants.map₂.toList do
    unless (`Minilib).isPrefixOf name && !name.isInternal do continue
    if info matches .thmInfo _ then thms := thms + 1 else others := others + 1
    let axs ← liftCoreM <| collectAxioms name
    for a in axs do
      unless allowedAxioms.contains a do bad := bad.push (name, a)
    if axs.contains `Minilib.completeness then
      usesCompleteness := usesCompleteness.push name
  logInfo m!"公理稽核：檢查 {thms} 條定理＋{others} 個定義／實例／結構；用到完備性的有 {usesCompleteness.size} 個"
  let names := (usesCompleteness.map toString).qsort (· < ·)
  logInfo m!"用到完備性：{names.toList}"
  if bad.isEmpty then
    logInfo "✔ 無 sorryAx、無白名單外公理"
  else
    for (n, a) in bad do logError m!"✘ {n} 依賴 {a}"
    throwError "公理稽核失敗：{bad.size} 處違規"
