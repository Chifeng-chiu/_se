/-
# Minilib.Calculus

微積分層的**匯入彙總檔**（相容舊的 `import Minilib.Calculus`）。

| 檔案 | 內容 | 公理 |
|---|---|---|
| `Minilib.Order` | 泛型有序域、序引理、`abs`／`min`／`max` | 0 |
| `Minilib.Real` | `Real`、`natCast`、Archimedean、√2 | 3 |
| `Minilib.Limits` | ε-δ 極限、導數、連續（泛型） | 0 |
| `Minilib.RealAnalysis` | EVT、IVT、Rolle、MVT（用到完備性） | 0 |
-/

import Minilib.Order
import Minilib.Real
import Minilib.Limits
import Minilib.RealAnalysis
