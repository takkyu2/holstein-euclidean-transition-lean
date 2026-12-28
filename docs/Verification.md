# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proof](../Solution.lean) · [Proof guide](Proof.md) ·
[Module map](Modules.md) · [Verify log](verification/verify.log) ·
[Compare log](verification/compare.log) ·
[Export audit](verification/export-audit.log) ·
[Axiom inventory](verification/axioms.log) ·
[Input manifest](verification/sources.sha256)

This document records the complete Linux x86-64 verification executed on
28 December 2026 UTC (`10:48:41` to `11:16:58` UTC) together with the
post-packaging integrity checks on this standalone repository.

## Summary of the Linux timed verification run

One fresh single-pass verification ([`scripts/verify.sh`](../scripts/verify.sh),
`VERIFY_JOBS=3`, one thread per Lean worker) compiled the isolated
[`Challenge.lean`](../Challenge.lean) module, all 1,672 proof-closure modules
(`Solution.lean` and all 1,671 `Holstein/` modules), [`Axioms.lean`](../Axioms.lean),
[`checks/corner.lean`](../checks/corner.lean), and the generated full-inventory
`Audit.lean` into a clean output directory (`.lake/verify-rqbrmbfz`) with zero
warnings on all proof modules, audited all **9,286** named public declarations,
and immediately ran [`scripts/compare.sh`](../scripts/compare.sh) on the
resulting exports inside `bubblewrap` using both
`con-ron --jobs=2 --verified` and Lean's default kernel.

| Phase | Exit code | Wall time | Max single-process RSS |
| --- | ---: | ---: | ---: |
| Source checks, isolated build, 9,286-declaration axiom audit, artifact digest | 0 | 1,448.83 s | 2,095,816 KiB (2.00 GiB) |
| Isolated `Challenge` export (`3,266,248` lines, `176,591,460` bytes) | 0 | 12.08 s | 3,382,640 KiB (3.23 GiB) |
| `Solution` export (`11,690,879` lines, `625,575,214` bytes) | 0 | 38.90 s | 4,086,480 KiB (3.90 GiB) |
| Lake Comparator (`con-ron --jobs=2 --verified` + Lean default) | 0 | 193.01 s | 1,161,996 KiB (1.11 GiB) |
| **Entire pass** | **0** | **1,697.51 s** | **4,086,480 KiB (3.90 GiB)** |

Overall CPU time measured by GNU `time` was `2,429.26 s` user and `748.42 s`
system. [`scripts/resources.py`](../scripts/resources.py) sampled the process
tree at 2-second intervals (`835` samples, recorded in
[`docs/verification/usage.log`](verification/usage.log)), observing a peak
summed RSS across up to 10 concurrent processes / 25 threads of
`5,825,124 KiB` (`5.56 GiB`).

In [`docs/verification/compare.log`](verification/compare.log),
`con-ron --jobs=2 --verified` accepted **67,647** exported declarations
(including reachable Mathlib and Lean core declarations), followed by Lean's
default kernel accepting the identical `Solution` export, terminating with
`Your solution is okay!`. Both export SHA-256 digests were rechecked after
comparison ([`docs/verification/compared.json`](verification/compared.json)).

In addition, [`checks/export_audit.py`](../checks/export_audit.py) independently
walked the exported NDJSON records
([`docs/verification/export-audit.log`](verification/export-audit.log)):
`1` target theorem type and `305` reachable auxiliary `HH` declarations matched
across `15,028` expression pairs (with `sorryAx` appearing only in the
challenge proof slot and absent from the solution axioms), and all `36` key
direct proof references inside the solution proof values were verified.

## Axiom inventory and isolation audit

[`scripts/verify.py`](../scripts/verify.py) enforces strict isolation between
[`Challenge.lean`](../Challenge.lean) and [`Solution.lean`](../Solution.lean):

* [`Challenge.lean`](../Challenge.lean) (993 physical lines, 53,074 bytes, 10
  direct `Mathlib.*` imports; Palomar `audit_challenge_sources` reported
  `source_count=12`, `trust_level=high`, `untrusted_sources=[]`) is compiled in
  its own directory using only the trusted Mathlib/Lean search path; its single
  intentional `sorry` slot on `HH.euclidean_transition` produces the sole
  challenge warning ([`docs/verification/challenge.log`](verification/challenge.log))
  and never enters the proof dependency closure.
* [`Holstein/Specification.lean`](../Holstein/Specification.lean) matches the
  complete definition prefix of `Challenge.lean` byte for byte, and the target
  theorem signature in `Solution.lean` matches `Challenge.lean` verbatim before
  kernel-level comparison.
* All 1,675 `.lean` files (`107,437` physical lines, longest `993` lines) start
  with `module`, contain zero `native_decide` or forbidden
  metaprogramming/unsafe tokens, and all 1,672 modules in the `Solution` import
  closure compile with zero `sorry` placeholders and zero diagnostics.
* The raw concatenated `#print axioms` transcript in
  [`docs/verification/axioms.log`](verification/axioms.log) covers all **9,286**
  named public declarations in the proof closure (60 checkpoints in
  [`Axioms.lean`](../Axioms.lean) plus 9,226 additional named declarations,
  including 6,626 `theorem` declarations):

| Axiom dependency set | Named declarations |
| --- | ---: |
| `propext`, `Classical.choice`, `Quot.sound` | 8,884 |
| `propext`, `Quot.sound` | 149 |
| `propext` | 70 |
| `Quot.sound` | 13 |
| `Classical.choice` | 4 |
| none | 166 |
| **Total** | **9,286** |

`HH.euclidean_transition` depends exclusively on
`[propext, Classical.choice, Quot.sound]`.

## Standalone packaging updates after the timed run

The Linux timed run above was recorded on the pre-packaging source tree
(`build inputs sha256`: `1336705f2193de6fba8b3b5b0905520405a266e9f745fc2d0c0db72856e039f9`,
pre-packaging `lean-sha256`: `fef75a784edd383d3a8c1da5018b3a22f2a6a79891ad02de0a42f4d2cd62735e`).
Standalone packaging for public release and Palomar readiness made only
strictly non-mathematical updates:

1. **Comment-only cleanups across fourteen Lean files:**
   cleaned module-header and docstring comments in `Challenge.lean`,
   `Holstein/Specification.lean`, `Solution.lean`, `Holstein/Fock01.lean`–`Fock09.lean`,
   `Holstein/Rotate01.lean`–`Rotate02.lean`, and `Holstein/Radial.lean` to
   remove internal workspace paths and draft labels while preserving exact
   physical line counts across all 1,675 files (and keeping `Challenge.lean`
   byte-identical in its definition prefix to `Holstein/Specification.lean`,
   updating the corresponding docstring split string in `scripts/verify.py`).
   `Axioms.lean` and `checks/corner.lean` are 100% byte-for-byte unchanged.
   Comment-stripped comparison confirms that **100% of executable Lean code,
   definitions, theorem statements, and proof terms across all 1,675 `.lean`
   files are byte-for-byte identical** to the VM-verified build (invariant
   code-only SHA-256
   `fecd1d61c7ca5041010c69c345dda510eedacc7c7b06bdeeb4e4661d278e0f3c`, total
   `107,437` lines).
2. **Removed internal draft manuscript outputs and development notes:**
   omitted `PROGRESS.md`, `output/pdf/`, internal draft manuscript build files
   (`docs/paper.md`, `docs/figures.py`, `docs/layout.tex`, `docs/typeset.py`),
   109 intermediate Japanese development notes, and superseded run logs so the
   standalone repository stays compact and focused strictly on the Lean
   formalization, canonical verification logs, and finite diagnostics.
3. **English documentation, Palomar v0.4 metadata, and offline checker:**
   upgraded [`formalization.yaml`](../formalization.yaml) to v0.4 person-object
   author and maintainer records and published background provenance, added
   [`CITATION.cff`](../CITATION.cff),
   [`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml),
   and cross-platform [`scripts/check.py`](../scripts/check.py), consolidated
   the canonical verification transcripts under `docs/verification/`, and wrote
   the English documentation suite (`README.md`, `docs/Proof.md`,
   `docs/Modules.md`, `docs/Verification.md`, `checks/README.md`).

## Pinned environment and cryptographic fingerprints

| Item | Verified value |
| --- | --- |
| Linux verification host | x86-64 Linux (`7.0.0-1022-gcp`), Python `3.12.3`, Git `2.43.0` |
| Lean toolchain | `leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (9 pinned packages, 36 direct imports) |
| Palomar `con-ron` (`v4.37.0-rc2`) SHA-256 | `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| Apache-2.0 [`LICENSE`](../LICENSE) SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` |
| Code-only Lean SHA-256 (1,675 files, invariant before/after packaging) | `fecd1d61c7ca5041010c69c345dda510eedacc7c7b06bdeeb4e4661d278e0f3c` |
| Standalone `lean-sha256` (1,675 Lean files) | `f2a4c145209be7e121073592e31a4cba9e5e16422e47946a76565cdc2447a154` |
| Pre-packaging `lean-sha256` (Linux VM timed run) | `fef75a784edd383d3a8c1da5018b3a22f2a6a79891ad02de0a42f4d2cd62735e` |
| Pre-packaging `build inputs sha256` (Linux VM timed run) | `1336705f2193de6fba8b3b5b0905520405a266e9f745fc2d0c0db72856e039f9` |
| Pre-packaging isolated artifacts SHA-256 | `7f0f0840894693d7c9452a0a8fe7e6402ae5f0fbed1a0933c8828d26a3dc1a46` |
| `Challenge.ndjson` export SHA-256 (timed run) | `47e52fadb374601e695f662a94d4a9fdf31cac2a15e928a1f0c0e674c2837e36` |
| `Solution.ndjson` export SHA-256 (timed run) | `b8d421ffff8edd01c7bb5e3c79ffdae418acf2d556c3a6fb6132d4c04f3ad68c` |
| Standalone `inputs-sha256` (1,689 verification inputs in [`sources.sha256`](verification/sources.sha256)) | `d1350cfd2cdb295ca953e32864a4044f86587acf0f24f0001be01e2e9343376e` |

## Reproducing the verification

Offline manifest and static contract checking (no Lean installation required):

```bash
python3 -B scripts/check.py --manifest
sha256sum -c --quiet docs/verification/sources.sha256
```

Full clean build, 9,286-declaration axiom audit, and dual-kernel comparison on
a Linux x86-64 host with Lean 4.36.0 (`elan`), `bubblewrap`, and Palomar's
`con-ron` (`/opt/palomar/bin/con-ron` and `/opt/palomar/PalomarSubmission`):

```bash
set -euo pipefail
source scripts/env.sh
mapfile -t imports < <(awk '
  $1=="import" && $2~/^Mathlib\./ {print $2}
  $1=="public" && $2=="import" && $3~/^Mathlib\./ {print $3}
' Challenge.lean Holstein/*.lean | sort -u)
lake exe cache get "${imports[@]}"
unset VERIFY_CONTINUE
VERIFY_JOBS=3 /usr/bin/time \
  -f 'overall elapsed_s=%e user_s=%U system_s=%S max_process_rss_KiB=%M exit=%x' \
  scripts/verify.sh
```

These checks constitute a local self-assessment rather than independent peer
review or hosted Palomar Registry certification.
