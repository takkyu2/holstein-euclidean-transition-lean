# Module Map and Provenance

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proof](../Solution.lean) · [Proof guide](Proof.md) ·
[Verification](Verification.md) · [Finite diagnostics](../checks/README.md)

The repository contains **1,675 Lean 4.36.0 `module` files** (`107,437` physical
lines, longest file `993` lines):

* **3 top-level entry files and 1 standalone audit file:**
  [`Challenge.lean`](../Challenge.lean) (independent statement importing only
  10 pinned `Mathlib` submodules; 993 lines, 53,074 bytes),
  [`Solution.lean`](../Solution.lean) (public proof of
  `HH.euclidean_transition`, importing `Holstein.CertifyTori` and never
  importing `Challenge.lean`), [`Axioms.lean`](../Axioms.lean) (60 named
  `#print axioms` checkpoints), and [`checks/corner.lean`](../checks/corner.lean)
  (standalone pressure-corner axiom audit).
* **1,671 modules in [`Holstein/`](../Holstein/):** every module in
  [`Holstein/`](../Holstein/) belongs to the transitive import closure of
  `Solution.lean` (`1,672` modules total in the proof closure; zero unreachable
  or unused modules).

## Thematic map of `Holstein/` (1,671 modules)

| Stage | Representative modules and families | Role |
| --- | --- | --- |
| Specification and final assembly | `Specification`, `CertifyFlux`, `CertifyTori`, `DirectSites`, `DirectBoundary`, `DirectComplete`, `DirectThree`, `DirectTwo`, `DirectPlane`, `DirectCorner`, `CoveredCorner` | Mirrors `Challenge.lean` definitions identically, certifies `Operators`, `Tori`, `FluxLaw`, and assembles `Euclidean.Direct d` for $d \in \lbrace 2, 3 \rbrace$ into `HH.euclidean_transition`. |
| Displaced Fock space, CAR, and cutoff removal | `Fock01`–`Fock09`, `Rotate01`–`Rotate02`, `AnalyticHeat`, `Uniform`, `Bulk`, `Crystal`, `Wires`, `ZModel`, `Thermal*`, `Complex*` | Displaced oscillator algebra, lattice CAR, spectral eigenbasis reconstruction (`CompleteGibbs`), finite-volume thermodynamics, uniform Schrieffer–Wolff pressure bounds, complex Peierls entireness, vertex-transitive crystal geometry, and all-integer-period thermodynamic pressure limit. |
| Single-cell two-disk variational problem | `Cell*` (12), `UnitZ`, `Radial`, `Exclude`, `ShiftZ`, `JumpError`, `Spin*`, `Center*`, `Select*`, `Stationary`, `Minima`, `Intercept` | Total-spin multiplet representation of a $K_{m,m}$ cell, exact radial inversion proving $T'''(y) > 0$ to exclude asymmetric transverse minima, unique crossing $H$, branch slopes $(z, v)$, finite-cell balance centers, and jump-accuracy bound. |
| Matched-label angular traces and oblique odd-period cuts | `Period*` (20), `Port*` (26), `Marks*` (13), `Color*` (8), `Mesh*` (7), `Bundle*` (17), `Transfer*` (16), `Relay*` (12), `Sew*` (20), `Fold*` (6), `Lock*` (12), `Replica*` (8), `Board*` (22), `Shard*` (22), `Seam*` (9), `Bough*` (32), `Prism*` (12), `Draws`, `OneList`, `PhysicalPrecision` | Exact $2N$-angle trace representation, matched-index intercell sums, ordered-moment reduction, oblique height $n_s(x) = (x_1 + 3 x_2 + 7 x_3 + 80 s) \bmod L$ with tree seam components of size $\le 8$, bank-pairing Cauchy–Schwarz, fermion-string elimination, and three-band slice reconstruction of arbitrary real second differences. |
| Integrated-angle Pirogov–Sinai theory and full field coverage | `Gas`, `Tri*` (9), `Wall*` (14), `Corner*` (5), `DensityPin`, `Compressibility`, `Vac*` (7), `Tilt*` (6), `Atlas*` (11), `Wide*` (3), `Aligned*` (5), `PhysicalStep`, `ChartPoint`, `Interface` | Signed-weight deletion recursion, covariant local site scores, integrated-angle constrained pressures, simultaneous three-color contour induction, pressure corner and inverse-density pinning (`Rounding`, `Located`), vacancy saturation exclusion (`Doped`), and uniform full-window coverage of $[0, \bar{h}]$. |
| Electronic, oscillator, sitewise, and charge-side phase responses | `Osc*` (20), `Charge*` (9), `Axial*` (6), `Lens*` (26), `Web*` (13), `Needle*` (14), `Ward*` (19), `Polar*` (6), `WaveTest`, `Weak*` (2), `Current*` | Sparse marked-cell thinning and connectivity bounds, staggered charge and unbounded oscillator displacement LRO, four-term sitewise contrast isolating individual physical sites, two-bond complex source Hessian decay, vanishing winding stiffness, and $O(k^2 + e^{-L/32})$ transverse-wave response. |
| Exact $4\pi$ periodicity, cosine lift, multiscale elimination, and 3D ODLRO | `Wick*` (23), `Bloom*` (14), `Arc*` (37), `Loop*` (36), `Wave*` (73), `Harmonic*` (8), `Grove*` (32), `Trunk*` (52), `Flip*` (27), `Crest*` (16), `Keel*` (47), `Sheet*` (39), `Glow*` (18), `Globe*` (17), `Deck*` (19), `Bend*` (20), `Rail*` (24), `Join*` (24), `Melt*` (26), `Shadow*` (12), `Cove*` (10), `Sea*` (10), `Sprig*` (8), `Opposite*` (8), `Double*` (8), `Thinning*` (4), `Canopy*` (5), `Spread*` (14) | Smooth $2\pi$-periodic extension preserving $4\pi$ electronic periodicity, positive Gaussian lift of $e^{-K(1 - \cos x)}$, integer cochain exactness with support, midpoint convexity inequalities, nested harmonic-decay shells, multiscale circulation and sign elimination, local defect removal, transverse and winding stiffness $\ge \lambda/6$, and 3D bare pair ODLRO ($G_{xy} \ge B/2$). |
| 2D relative multiscale dipole bounds and Mermin–Wagner envelope | `Drum*` (81), `Mask*` (10), `Plane*` (8), `Planar*` (2), `Gauge*` (9), `InactiveCorner` | Relative variance contraction across translated dipole averages at scales $s_n = 2^{1024 n}$, winding-sector shifts with local clearance, disconnected inactive-component $\pi$-shift cancellation yielding $(B/8)(1 + r)^{-1/1024}$, and cutoff-uniform charge-conjugation upper envelope $e^\nu(1 + r)^{-\nu}$ with $0 \le M \le 32 V e^\nu (1 + L)^{-\nu} \mathbf{1}$. |
| Static pair susceptibility and boundary uniqueness | `Kubo*` (17), `Pair*` (12) | Weighted tangent lower bound and exponential chord upper bound for imaginary-time pair correlations, displaced-oscillator commutator recurrences, cutoff-removed $\lvert \chi_L - \beta S_L \rvert \le \beta(2 + \beta C_*)$ and $0 \le \chi_L \le \beta(S_L + 2)$, checkerboard row-sum ceiling $K_{d,m}$, 3D extensive growth, 2D subextensive divergence, and susceptibility-only boundary uniqueness. |

## Scripts and independent diagnostics

* [`scripts/verify.sh`](../scripts/verify.sh), [`scripts/verify.py`](../scripts/verify.py),
  [`scripts/resources.py`](../scripts/resources.py), [`scripts/compare.sh`](../scripts/compare.sh),
  and [`scripts/env.sh`](../scripts/env.sh): Linux x86-64 single-pass isolated
  clean verification, 9,286-declaration axiom audit, process-tree resource
  sampling, and dual-kernel Lake Comparator replay
  (`con-ron --jobs=2 --verified` and Lean's default kernel).
* [`scripts/check.py`](../scripts/check.py): cross-platform offline static
  contract, Palomar v0.4 metadata, license, Lean source, and SHA-256 input
  manifest validator (`python3 -B scripts/check.py --manifest`).
* [`checks/`](../checks/README.md): 34 deterministic Python finite-system
  diagnostics and their captured `.out` transcripts, plus
  [`checks/corner.lean`](../checks/corner.lean) and
  [`checks/export_audit.py`](../checks/export_audit.py). None supplies any
  premise to the formal proof.

## Provenance

* All mathematical theorems, proofs, and specifications in this repository are
  authored by Kou Misaki under Apache-2.0 and developed with OpenAI Codex in
  Lean 4.36.0 / Mathlib v4.36.0.
* The full-Fock displaced oscillator foundations (`Fock01`–`Fock09`) and local
  rotation lemmas (`Rotate01`–`Rotate02`) adapt reusable infrastructure from the
  author's private Apache-2.0 Hubbard–Holstein development workspace; all
  decorated Euclidean lattice geometry, odd-period oblique seam cuts,
  integrated-angle Pirogov–Sinai proofs, multiscale sign elimination, 2D
  relative dipole bounds, and static pair susceptibility proofs are developed
  here so that this standalone repository depends solely on Lean 4.36.0 and the
  nine pinned packages in [`lake-manifest.json`](../lake-manifest.json).
* No theorem from external research literature is assumed as an axiom; all
  analytical, spectral, and combinatorial arguments are proved from first
  principles inside the 1,672-module proof closure.
