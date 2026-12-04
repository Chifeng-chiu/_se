#!/usr/bin/env bash
# budget.sh — 檢查可讀性規則（見 doc/roadmap.md §2）：單一檔案（函式庫與範例）與單一證明的長度。
# 總行數只記錄、不設上限。超標只印警告；加 --strict 則以非零碼結束（供 CI 擋下）。
set -uo pipefail
cd "$(dirname "$0")/.."

MAX_FILE=1000    # 單一檔案行數
MAX_PROOF=120    # 單一定理（含證明）行數

strict=0; [[ "${1:-}" == "--strict" ]] && strict=1
fail=0

total=$(cat Minilib/*.lean | wc -l | tr -d ' ')
echo "函式庫總行數：$total（只記錄，不設上限）"

for f in Minilib/*.lean Examples/*.lean; do
  n=$(wc -l < "$f" | tr -d ' ')
  (( n > MAX_FILE )) && { echo "⚠ $f：$n 行（上限 $MAX_FILE）"; fail=1; }
done

# 單一定理長度：從 theorem 行到下一個宣告／區段標記
long=$(awk -v max="$MAX_PROOF" '
  function flush() { if (name != "" && c > max) printf "⚠ %s：%d 行（上限 %d）\n", name, c, max; name="" }
  /^(@\[[^]]*\] )?(theorem|noncomputable def|def|instance|noncomputable instance|class|structure|abbrev|namespace|end|section|\/-)/ { flush() }
  /^(@\[[^]]*\] )?theorem / { for (i = 1; i <= NF; i++) if ($i == "theorem") { name = FILENAME ":" $(i+1); break }; c = 0 }
  { c++ }
  END { flush() }' Minilib/*.lean)
[[ -n "$long" ]] && { echo "$long"; fail=1; }

if [[ -d .lake/build/lib/lean/Minilib ]]; then
  size=$(du -ch .lake/build/lib/lean/Minilib/*.olean .lake/build/lib/lean/Minilib.olean | tail -1 | cut -f1)
  echo ".olean 總大小：$size（只記錄）"
fi

(( fail == 0 )) && echo "✔ 單檔與單一證明長度都在上限內"
(( strict == 1 )) && exit $fail
exit 0
