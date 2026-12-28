#!/usr/bin/env bash
# One topologically scheduled clean build. No second serial build.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
[[ $# == 0 ]] || { echo 'usage: VERIFY_JOBS=2 scripts/verify.sh' >&2; exit 2; }
mkdir -p .lake
exec 9>.lake/holstein-verify.lock
flock -n 9 || { echo 'A verification process is already running.' >&2; exit 2; }
JOBS=${VERIFY_JOBS:-2}
[[ $JOBS =~ ^[1-4]$ ]] || { echo 'VERIFY_JOBS must be in 1..4.' >&2; exit 2; }
echo "Start $(date -u +%FT%TZ)"
/usr/bin/time -f 'build pass elapsed_s=%e max_process_rss_KiB=%M exit=%x' \
  python3 -B scripts/verify.py build "$JOBS"
scripts/compare.sh
echo "Finish $(date -u +%FT%TZ)"
echo 'PASS  source checks, fresh build, axiom audit and both kernel checks'
