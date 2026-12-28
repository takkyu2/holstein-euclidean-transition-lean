#!/usr/bin/env bash
# Reuse the exact isolated build attestations. Never rebuild or edit comparator.json.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
[[ $# == 0 ]] || { echo 'usage: scripts/compare.sh' >&2; exit 2; }
exec 8>.lake/holstein-compare.lock
flock -n 8 || { echo 'A comparison is already running.' >&2; exit 2; }
root=$(pwd -P)
dir=$(mktemp -d "$root/.lake/compare.XXXXXXXX")
config="$dir/config.json"
trap 'rm -f -- "$config" "$dir"/{targets,Challenge.path,Solution.path}' EXIT
python3 -B scripts/verify.py prepare "$dir"
prefix=$(lean --print-prefix)
read -r -a targets < "$dir/targets"
for module in Challenge Solution; do
  read -r path < "$dir/$module.path"
  echo "Exporting $module"
  LEAN_PATH="$path" /usr/bin/time -f 'export elapsed_s=%e max_process_rss_KiB=%M exit=%x' \
    "$prefix/bin/leanexport" "$module" -- "${targets[@]}" > "$dir/$module.ndjson"
  (cd "$dir" && wc -lc "$module.ndjson" && sha256sum "$module.ndjson" | tee -a exports.sha256)
done
echo 'Comparing declarations, running con-ron --jobs=2 --verified and Lean default'
/usr/bin/time -f 'comparator elapsed_s=%e max_process_rss_KiB=%M exit=%x' \
  lake comparator --config "$config" \
    --challenge-from-export "$dir/Challenge.ndjson" \
    --solution-from-export "$dir/Solution.ndjson" 2>&1 | tee "$dir/comparator.log"
grep -Fxq 'con-ron kernel accepts the solution' "$dir/comparator.log"
grep -Fxq 'Lean default kernel accepts the solution' "$dir/comparator.log"
[[ $(grep -c ' kernel accepts the solution' "$dir/comparator.log") == 2 ]]
python3 -B scripts/verify.py record "$dir"
