# Direct First-Order Transition from Charge-Density-Wave Order to Pairing in Finite-Frequency Hubbard–Holstein Models on Decorated Lattices

Consider the finite-frequency Hubbard–Holstein model with repulsive on-site
interaction $U = 1$, phonon frequency $\omega = 1$, and linear electron–phonon
coupling $g = 1$ (one untruncated quantum harmonic oscillator per spinful
electron site) on periodic $d$-dimensional decorated Euclidean tori
$`\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^d \times \mathbb{Z}_2 \times \mathbb{Z}_m`$
($d \in \lbrace 2, 3 \rbrace$, $L \ge 3$). Each unit cell
$x \in (\mathbb{Z}/L\mathbb{Z})^d$ consists of two $m$-site sublattices
($A$ and $B$) joined internally by the complete bipartite graph $K_{m,m}$, while
neighboring cells $x$ and $x \pm e_a$ ($1 \le a \le d$) are coupled by
matched-index intercell bonds between opposite sublattices:
$(x, A, j) \sim (x \pm e_a, B, j)$. The resulting graph is connected, bipartite,
vertex-transitive, and regular of degree $m + 2d$ with $V = 2 m L^d$ electronic
sites. Every bond carries the same positive one-electron hopping amplitude
$t > 0$, with no auxiliary sites, no external magnetic flux, and no intersite
density–density interactions.

Writing $n_{i\sigma} = c_{i\sigma}^\dagger c_{i\sigma}$,
$Q_i = n_{i\uparrow} + n_{i\downarrow} - 1$, $Q = \sum_i Q_i$,
$X_i = b_i + b_i^\dagger$, and $d_i = c_{i\downarrow} c_{i\uparrow}$ for the
physical (undressed) on-site singlet pair annihilator, the grand-canonical
Hamiltonian is

$$
H_L(\mu)
  = \sum_i \Bigl[
      b_i^\dagger b_i
      + Q_i X_i
      + \bigl(n_{i\uparrow} - \tfrac{1}{2}\bigr)\bigl(n_{i\downarrow} - \tfrac{1}{2}\bigr)
      + \tfrac{3}{4}
    \Bigr]
    - \mu Q
    - t \sum_{\lbrace i, j \rbrace \in E_L} \sum_{\sigma}
      \bigl(c_{i\sigma}^\dagger c_{j\sigma} + c_{j\sigma}^\dagger c_{i\sigma}\bigr).
$$

Here the additive shift $3/4$ per site places the empty and doubly occupied
displaced atomic ground states at energy zero and leaves all densities,
correlations, and phase responses unchanged. Every finite section is formulated
in the charge-conditional displaced oscillator basis up to phonon rank $K$, and
the oscillator cutoff $K \to \infty$ is removed at each fixed finite torus
before taking the thermodynamic limit $L \to \infty$ across all integer side
lengths (including odd periods). Set

$$
C_- = \frac{e^{-2}(1 - e^{-2})}{2},
\qquad
\Delta = e^2,
\qquad
J = C_- t^2,
\qquad
\lambda = m J,
\qquad
\beta = \frac{c}{\lambda},
\qquad
\mu = \lambda h,
$$

with $h_c = \sqrt{\Delta^2 - 1}$, $\bar{h} = \Delta - 1/32$, and
$B = (e^{-2}/6)^2$. (In [`Challenge.lean`](Challenge.lean), `HH.J` denotes the
dimensionless constant $C_-$ and `HH.Euclidean.scale m t` denotes $\lambda = m C_- t^2$.)

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves all
microscopic, thermodynamic, correlation, stiffness, and static susceptibility
statements simultaneously in both dimensions $d \in \lbrace 2, 3 \rbrace$ in a
single unconditional target theorem
[`HH.euclidean_transition`](Solution.lean#L13):

**1. Direct first-order pressure corner and density jump at fixed finite $(m, t, \beta)$.**
For each $d \in \lbrace 2, 3 \rbrace$ and every sufficiently large
dimensionless scale $c$, the single-cell two-disk variational problem selects
a unique crossing $H \in (h_c, h_c + 4/c)$ with reference slopes
$z \in [0, e^{-c/32}]$ and $v = H/(\Delta + 1)$ ($v - z \in [4/5, 9/10]$).
For any tolerance $\eta > 0$, every sufficiently large finite cell size $m$,
and every sufficiently small hopping $t > 0$ (with $\beta = c/\lambda \ge 2$
fixed before $\mu$ varies), there is a transition field
$h_{\mathrm{tr}} \in (h_c, \bar{h})$ with $\lvert h_{\mathrm{tr}} - H \rvert < \eta$
such that the infinite-volume pressure
$P(\mu) = \lim_{L \to \infty} (\beta V)^{-1} \log Z_L(\mu)$ (over all
integers $L \ge 3$) is even and convex, non-differentiable at
$\mu_* = \lambda h_{\mathrm{tr}}$, and exhibits an electron density jump from
$`a = 1 + P'_-(\mu_{\ast}) \in [1, 1.001)`$ to $`b = 1 + P'_+(\mu_{\ast}) \in (1.799, 1.901)`$
satisfying

$$
b - a \ge \frac{799}{1000},
\qquad
\left\lvert (b - a) - \frac{h_c}{\Delta + 1} \right\rvert
  \le 4 e^{-c/20} + e^{-c/32} + \frac{4}{c(\Delta + 1)} \longrightarrow 0.
$$

For every $s \in (a, b)$, $\mu_{\ast}$ is the unique global minimizer of
$P(\mu) - (s - 1)\mu$; in finite volume, inverse densities on every compact
subinterval $[p, q] \subset (a, b)$ collapse uniformly to $\mu_{\ast}$ with
diverging compressibility; every finite torus has exact half filling
$n_L(0) = 1$; and band saturation is uniformly excluded across
$h_{\mathrm{tr}} < h \le \bar{h}$ ($n_L(\lambda h) \le 2 - \delta$ for a
common $\delta > 0$).

**2. Full-interval checkerboard order versus pairing order meeting at the same corner.**
Let $C_{xy} = \langle C_x C_y \rangle$ be the cell-staggered charge
correlation, $\mathcal{X} = V^{-1} \sum_i \eta_i X_i$ the staggered
oscillator displacement, $G_{xy} = \langle D_x^\dagger D_y \rangle$ and
$M_{ij} = \langle d_i^\dagger d_j \rangle$ the bare cell-averaged and
sitewise pair correlations, $`Q_L(F) = \mathrm{d}^2 \mathcal{F}_L(s F)/\mathrm{d}s^2 \vert_{s=0}`$
the Peierls pair-phase curvature (with single-electron hop phase
$e^{\pm \mathrm{i} s F_e / 2}$), $\Upsilon_{L, a} = L^{2 - d} Q_L(E_a / L)$
the winding stiffness, $S_L = V \langle D^\dagger D \rangle$ the bare uniform
pair structure factor, and
$\chi_L = \beta V \int_0^1 Z_L^{-1} \mathrm{Tr}\bigl(e^{-(1 - s)\beta H_L} D^\dagger e^{-s \beta H_L} D\bigr)\,\mathrm{d}s$
the static pair susceptibility. Over all sufficiently large integer side
lengths $L = n + 600$ (including odd periods), the two adjoining intervals
satisfy the following bounds with $A_{m,t} = 48 \cdot 3^{14} (2m/t)^2$ and
$K_{d,m} = 2m(1 + 8d)^d$:

| Interval (fixed finite $m, t, \beta$) | Staggered charge & displacement | Bare on-site pair ($d_i = c_{i\downarrow} c_{i\uparrow}$) | Winding & static transverse stiffness |
| --- | --- | --- | --- |
| $0 \le h < h_{\mathrm{tr}}$ ($d = 2, 3$, includes half filling) | $C_{xy} \ge 6/25$, $\langle \mathcal{X}^2 \rangle \ge 2/5$ | $\lvert G_{xy} \rvert \le e^{-r/4}$, $\lvert M_{ij} \rvert \le A_{m,t} e^{-r/4}$ ($x \ne y$); $S_L \le K_{d,m}$, $\chi_L \le \beta(K_{d,m} + 2)$, $M \le (1 + A_{m,t}) K_{d,m} \mathbf{1}$ | $\Upsilon_{L,a} \to 0$, $R_L(F) \to 0$ on flat profiles, and $\lvert R_L(F) \rvert \le A(h)(4 k^2 + 4 e^{-L/32})$ on transverse cosines |
| $h_{\mathrm{tr}} < h \le \bar{h}$, 3D | $\lvert C_{xy} \rvert \le 3 e^{-r/4}$ ($x \ne y$) | ODLRO: $G_{xy} \ge B/2$ ($x \ne y$), $\langle D^\dagger D \rangle \ge B/4$, sitewise $M_{ij} \ge B/4$ at large separation, macroscopic eigenvalue $\ge V B/4$, $\chi_L \ge \beta V B/8$, $\chi_L / (\beta S_L) \to 1$ | $\Upsilon_{L,a} \ge \lambda/6$, $Q_L(F) \ge (\lambda/6) I(F)$ for all transverse $F$ (including transverse cosines) |
| $h_{\mathrm{tr}} < h \le \bar{h}$, 2D | $\lvert C_{xy} \rvert \le 3 e^{-r/4}$ ($x \ne y$) | Two-sided algebraic bounds: $(B/8)(1 + r)^{-1/1024} \le G_{xy} \le e^\nu(1 + r)^{-\nu}$ ($r \ge 10^4$) and sitewise $(B/16)(1 + r)^{-1/1024} \le M_{ij} \le e^\nu(1 + r)^{-\nu}$ with $\nu = (2 + 2048 \beta t m)^{-1} > 0$; **zero condensate fraction** uniformly in $\mu$ and $L \ge 3$ ($0 \le M \le 32 V e^\nu(1 + L)^{-\nu}\mathbf{1}$); subextensive divergence $S_L, \chi_L \to \infty$, $\chi_L/(\beta S_L) \to 1$, $\chi_L/(\beta V) \to 0$ uniformly in $\mu$ | $\Upsilon_{L,a} \ge \lambda/6$, $Q_L(F) \ge (\lambda/6) I(F)$ for all transverse $F$ (including transverse cosines) |

**3. Three-way coincidence of the unique transition point.**
Because $m$ is held finite before $L \to \infty$, the two-dimensional pair
phase obeys the Mermin–Wagner–Hohenberg constraint (zero condensate fraction
even in nonuniform modes, two-sided power-law decay, and subextensively
divergent $\chi_L$) rather than mean-field condensation. Across $[0, \bar{h}]$,
(i) the skipped-density pin (`Located`), (ii) the separation between
checkerboard and pairing order/stiffness (`Checkerboard` vs `Coherent`), and
(iii) the boundary between bounded and divergent static pair susceptibility
$\chi_L$ (`UniqueBoundary`) all uniquely determine the identical transition
field $h_{\mathrm{tr}}$.

[Independent specification](Challenge.lean) · [Proof](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Module map and provenance](docs/Modules.md) ·
[Verification](docs/Verification.md) · [Finite diagnostics](checks/README.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Verified target and specification structure

[comparator.json](comparator.json) registers the single comparison target
`HH.euclidean_transition` for Lake Comparator.
[Challenge.lean](Challenge.lean) (993 physical lines, 53,074 bytes, within
Palomar's 1,000-line / 100 KiB limit) imports only 10 pinned `Mathlib`
submodules and states the complete microscopic model, cutoff-removal laws,
spectral reconstruction, Peierls flux responses, static susceptibility, and
two- and three-dimensional transition theorems from first principles, with one
intentional `sorry` slot on `HH.euclidean_transition`.
[Solution.lean](Solution.lean) proves `HH.euclidean_transition` from
[`Holstein/`](Holstein/) (1,671 modules) without importing `Challenge.lean`,
contains zero `sorry` placeholders across all 1,672 proof-closure modules, and
depends solely on Lean's three standard axioms (`propext`, `Classical.choice`,
and `Quot.sound`).

| Component in `Challenge.lean` | Mathematical content | Primary proof entry points |
| --- | --- | --- |
| [`Microscopic`](Challenge.lean#L226), [`LatticeCAR`](Challenge.lean#L270) | Displaced oscillator recursion and orthogonality, exact original-basis atomic eigenvalue equation ($U = g = \omega = 1$), lattice CAR, bare pair overlap $e^{-2}$, and exact virtual amplitudes $C_- = e^{-2}(1 - e^{-2})/2$ and $\Delta = e^2$. | [Fock01](Holstein/Fock01.lean), [Fock02](Holstein/Fock02.lean), [Fock04](Holstein/Fock04.lean), [Fock09](Holstein/Fock09.lean) |
| [`Variational`](Challenge.lean#L240), [`WaveOrder`](Challenge.lean#L292), [`FarOrder`](Challenge.lean#L310) | Full-Fock ground-state attainment, domain and eigenvalue equations, charge/pair order-matrix limits, and long-distance correlation weight bounds on general degree-budget graphs. | [Fock03](Holstein/Fock03.lean), [Fock04](Holstein/Fock04.lean), [Fock07](Holstein/Fock07.lean), [Fock09](Holstein/Fock09.lean) |
| [`Heat.ThermalValidity`](Challenge.lean#L354), [`Heat.FiniteThermodynamics`](Challenge.lean#L391), [`Spectrum.CompleteGibbs`](Challenge.lean#L481) | Full-Fock cutoff removal ($K \to \infty$), spectral eigenbasis completeness, eigenframe independence of Gibbs averages and pair matrices, exact canonical/grand-canonical trace sums, and strict monotonicity and compressibility derivative of finite-volume density. | [Fock05](Holstein/Fock05.lean), [Fock06](Holstein/Fock06.lean), [Fock08](Holstein/Fock08.lean), [Fock09](Holstein/Fock09.lean) |
| [`Euclidean.Operators`](Challenge.lean#L958), [`Euclidean.Tori`](Challenge.lean#L969), [`Euclidean.FluxLaw`](Challenge.lean#L947) | Vertex-transitive bipartite crystal geometry (`Crystal`), transverse cosine tests (`WaveTest`), entire even complex Peierls partition functions with genuine second derivatives matching cutoff-removed curvatures (`FluxLaw`), and finite-torus thermodynamic limits for all $L \ge 3$. | [Crystal](Holstein/Crystal.lean), [CertifyFlux](Holstein/CertifyFlux.lean), [CertifyTori](Holstein/CertifyTori.lean) |
| [`Euclidean.Selected`](Challenge.lean#L793), [`Euclidean.CornerAt`](Challenge.lean#L839), [`Euclidean.Doped`](Challenge.lean#L847) | Single-cell two-disk minimizer selection excluding asymmetric transverse branches, infinite-volume pressure limit over all $L \ge 3$, unique non-differentiable corner $\mu_{\ast}$ with density jump $b - a \ge 799/1000$ approaching $\sqrt{\Delta^2 - 1}/(\Delta + 1)$, finite-volume inverse-density pinning (`Rounding`, `Located`), and uniform exclusion of band saturation (`Doped`). | [UnitZ](Holstein/UnitZ.lean), [Exclude](Holstein/Exclude.lean), [CellSelection](Holstein/CellSelection.lean), [Bulk](Holstein/Bulk.lean), [CornerTheorem](Holstein/CornerTheorem.lean), [DensityPin](Holstein/DensityPin.lean), [VacDoped](Holstein/VacDoped.lean) |
| [`Euclidean.Checkerboard`](Challenge.lean#L910), [`Euclidean.Coherent`](Challenge.lean#L914), [`Euclidean.TraceControl`](Challenge.lean#L716), [`Euclidean.UniformPlane`](Challenge.lean#L758), [`Euclidean.UniqueBoundary`](Challenge.lean#L927), [`Euclidean.Direct`](Challenge.lean#L931) | Full-interval checkerboard charge/displacement LRO, exponential pair decay, vanishing winding and $O(k^2 + e^{-L/32})$ transverse wave stiffness, bounded $\chi_L$; vs. full-interval exponential charge decay, stiffness $\ge \lambda/6$, 3D bare pair ODLRO and extensive $\chi_L$, 2D two-sided algebraic pair bounds, uniform zero condensate fraction, subextensively divergent $\chi_L$, and three-way uniqueness of $h_{\mathrm{tr}}$. | [DirectThree](Holstein/DirectThree.lean), [DirectTwo](Holstein/DirectTwo.lean), [DirectSites](Holstein/DirectSites.lean), [DirectBoundary](Holstein/DirectBoundary.lean), [DirectComplete](Holstein/DirectComplete.lean), [KuboUniform](Holstein/KuboUniform.lean), [PlaneLimit](Holstein/PlaneLimit.lean) |
| [`HH.euclidean_transition`](Challenge.lean#L987) | Unifies all microscopic, full-Fock spectral, torus/flux, and two- and three-dimensional direct-transition theorems in one statement. | [Solution](Solution.lean#L13), [CertifyTori](Holstein/CertifyTori.lean) |

## How the proof works

The formal proof spans 1,671 modules in [`Holstein/`](Holstein/) organized into
eight stages:

1. **Full-Fock displaced oscillator algebra, CAR, and cutoff removal.**
   [`Holstein/Fock01.lean`](Holstein/Fock01.lean)–[`Fock09.lean`](Holstein/Fock09.lean)
   and [`Holstein/Rotate01.lean`](Holstein/Rotate01.lean)–[`Rotate02.lean`](Holstein/Rotate02.lean)
   establish the displaced number basis, lattice CAR, spectral reconstruction,
   cutoff-removed Gibbs averages, and uniform two-hop effective pressure
   estimates. [`Holstein/CertifyFlux.lean`](Holstein/CertifyFlux.lean) proves
   locally uniform convergence of complex Peierls partition sums on all
   integer tori $L \ge 3$, certifying genuine second derivatives for stiffness.
2. **Exact single-cell two-disk variational problem.**
   [`Holstein/UnitZ.lean`](Holstein/UnitZ.lean),
   [`Holstein/Radial.lean`](Holstein/Radial.lean),
   [`Holstein/Exclude.lean`](Holstein/Exclude.lean), and
   [`Holstein/CellSelection.lean`](Holstein/CellSelection.lean) solve the
   large $c$ two-disk variational free energy $f_h(A, B')$ for $c \ge 10^6$,
   ruling out asymmetric transverse minima via strict convexity of $T'(y)$
   ($y(X) = X / \tanh X$) and certifying the unique crossing $H$, branch slopes
   $(z, v)$, and surface-tension penalties ($P_{CS} \ge 2 K_0$, $K_0 > c/5$).
3. **Exact angular representation and odd-period oblique seam cuts.**
   [`Holstein/PeriodBody.lean`](Holstein/PeriodBody.lean),
   [`Holstein/PortJoint.lean`](Holstein/PortJoint.lean),
   [`Holstein/SeamHeight.lean`](Holstein/SeamHeight.lean),
   [`Holstein/SeamCodes.lean`](Holstein/SeamCodes.lean), and
   [`Holstein/PrismAssemble.lean`](Holstein/PrismAssemble.lean) rewrite the
   finite-volume electronic trace as an exact angular sum over matched-label
   cell insertions and control its signed cluster weights uniformly on all
   integer periods $L \ge 600$ (including odd $L$) via the oblique height
   $n_s(x) = (x_1 + 3 x_2 + 7 x_3 + 80 s) \bmod L$, whose monochromatic seam
   components are trees of at most 8 cells (4 in 2D) permitting arbitrary real
   bond phases to be gauged away on the seam, together with three-band slice
   reconstruction for arbitrary real second differences.
4. **Pirogov–Sinai interface theory with integrated angles and the pressure corner.**
   [`Holstein/Bulk.lean`](Holstein/Bulk.lean),
   [`Holstein/CornerTheorem.lean`](Holstein/CornerTheorem.lean),
   [`Holstein/DensityPin.lean`](Holstein/DensityPin.lean),
   [`Holstein/VacDoped.lean`](Holstein/VacDoped.lean), and
   [`Holstein/WideChart.lean`](Holstein/WideChart.lean) establish constrained
   pressures with integrated angles (never fixing an angle across an interface),
   peel off surface errors to obtain the unique non-differentiable corner
   $\mu_{\ast}$ with density jump $b - a \ge 799/1000$ approaching
   $\sqrt{\Delta^2 - 1}/(\Delta + 1)$ ([`Holstein/JumpError.lean`](Holstein/JumpError.lean)),
   pin all finite-volume inverse densities on $(a, b)$ to $\mu_{\ast}$, rule out band
   saturation, and cover the full field window $[0, \bar{h}]$ at a single fixed
   pair $(m, t)$.
5. **Electronic, oscillator, individual-site, and charge-side phase responses.**
   [`Holstein/OscLadder.lean`](Holstein/OscLadder.lean),
   [`Holstein/OscClip.lean`](Holstein/OscClip.lean),
   [`Holstein/LensPhysical.lean`](Holstein/LensPhysical.lean),
   [`Holstein/LensSites.lean`](Holstein/LensSites.lean),
   [`Holstein/WardSecond.lean`](Holstein/WardSecond.lean), and
   [`Holstein/PolarRates.lean`](Holstein/PolarRates.lean) prove staggered charge
   and unbounded oscillator displacement LRO on $[0, h_{\mathrm{tr}})$, isolate
   individual microscopic sites via a four-term finite-difference contrast while
   respecting matched intercell labels, and prove exponential decay of mixed
   phase Hessians yielding vanishing winding stiffness and
   $O(k^2 + e^{-L/32})$ transverse-wave response on the checkerboard side.
6. **Exact $4\pi$-periodic extension, positive cosine lift, and multiscale sign elimination.**
   [`Holstein/KeelCycle.lean`](Holstein/KeelCycle.lean) and
   [`Holstein/KeelOrder.lean`](Holstein/KeelOrder.lean) preserve the exact
   $4\pi$ single-electron phase periodicity on cluster components, lift
   $e^{-K(1 - \cos x)}$ into a positive Gaussian integral over integer bond
   variables, eliminate circulation and displaced-center signs inductively over
   disjoint scales while preserving uniform convexity $15 k_0 / 16$ to
   $17 k_0 / 16$, and deduce transverse and winding stiffness $\ge \lambda/6$
   in both dimensions plus 3D bare pair ODLRO ($G_{xy} \ge B/2$).
7. **2D relative multiscale dipole bounds and Mermin–Wagner upper envelope.**
   [`Holstein/DrumPlane.lean`](Holstein/DrumPlane.lean),
   [`Holstein/DrumContract.lean`](Holstein/DrumContract.lean),
   [`Holstein/DrumPower.lean`](Holstein/DrumPower.lean), and
   [`Holstein/DrumHigh.lean`](Holstein/DrumHigh.lean) propagate relative
   variance contractions across translated dipole averages, keep all nonzero 2D
   winding sectors, cancel auxiliary bonds on disconnected inactive components
   by a $\pi$-shift symmetry, and obtain the distance-dependent lower bound
   $G_{xy} \ge (B/8)(1 + r)^{-1/1024}$ for all $r \ge 10^4$. Independently,
   [`Holstein/PlaneLimit.lean`](Holstein/PlaneLimit.lean) and
   [`Holstein/PlanarUpper.lean`](Holstein/PlanarUpper.lean) use a cutoff-uniform
   charge-conjugation estimate to prove $\lvert M_{ij} \rvert \le e^\nu (1 + r)^{-\nu}$
   and $0 \le M \le 32 V e^\nu (1 + L)^{-\nu} \mathbf{1}$ uniformly in $\mu$
   and $L \ge 3$.
8. **Static pair susceptibility and three-way uniqueness of the boundary.**
   [`Holstein/KuboLimit.lean`](Holstein/KuboLimit.lean),
   [`Holstein/KuboChord.lean`](Holstein/KuboChord.lean),
   [`Holstein/KuboUniform.lean`](Holstein/KuboUniform.lean),
   [`Holstein/PairCeiling.lean`](Holstein/PairCeiling.lean),
   [`Holstein/PairSignal.lean`](Holstein/PairSignal.lean),
   [`Holstein/PairVolume.lean`](Holstein/PairVolume.lean),
   [`Holstein/PlaneScaling.lean`](Holstein/PlaneScaling.lean), and
   [`Holstein/DirectBoundary.lean`](Holstein/DirectBoundary.lean) prove
   $\lvert \chi_L - \beta S_L \rvert \le \beta(2 + \beta C_{\ast})$ and
   $0 \le \chi_L \le \beta(S_L + 2)$ uniformly in $L \ge 3$ after cutoff
   removal, establishing bounded $\chi_L$ on $[0, h_{\mathrm{tr}})$, extensive
   growth in 3D and subextensive divergence in 2D on $(h_{\mathrm{tr}}, \bar{h}]$,
   and uniqueness of $h_{\mathrm{tr}}$ across all three criteria.

See [docs/Proof.md](docs/Proof.md) for the detailed mathematical guide and
[docs/Modules.md](docs/Modules.md) for the complete module map and provenance.

## Scope and non-claims

To keep the formal claims transparent, the following questions lie outside the
scope of `HH.euclidean_transition`:

* **Decorated versus undecorated lattices:** the theorem establishes existence
  for fixed finite decorated unit cells of $2m$ sites (degree $m + 2d$) on the
  2D and 3D tori, without practical thresholds for $c, m, t$ and without
  claiming extension to the undecorated one-site square or simple cubic lattice.
* **Coexistence state and off-corner differentiability:** the theorem allows
  phase coexistence at the unique corner $\mu_{\ast}$ without classifying pure states
  or mixing ratios at $\mu_{\ast}$, and makes no assertion regarding pressure
  differentiability at fields other than $\mu_{\ast}$.
* **Sharp 2D exponents and temperature-driven BKT transition:** the 2D pair
  bounds prove a strictly positive lower exponent $1/1024$ and upper exponent
  $\nu = (2 + 2048 \beta t m)^{-1}$ without determining the exact algebraic
  exponent, establishing a universal stiffness jump, or proving uniqueness of a
  temperature-driven BKT transition.

## Independent finite diagnostics

Thirty-four deterministic Python diagnostic scripts in
[`checks/`](checks/README.md) (completely separate from Lean and supplying no
premise to the proof), together with the standalone Lean corner-audit module
[`checks/corner.lean`](checks/corner.lean) and export-structure auditor
[`checks/export_audit.py`](checks/export_audit.py), independently verify the
single-cell variational equations, matched-label sums, oblique odd-period seam
trees, exact angular trace identities, bare-pair Kubo overlaps and two-particle
block traces, and 2D Gaussian winding duality.

## Verification

Verification requires Lean 4.36.0 and the pinned Mathlib v4.36.0 specified in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json),
together with Git, Bash, `elan`, and Python 3.12+ (plus `bubblewrap` and
Palomar's `con-ron` on Linux for [`scripts/compare.sh`](scripts/compare.sh)).
Offline static and manifest verification requires only Python 3:

```sh
python3 -B scripts/check.py --manifest
sha256sum -c --quiet docs/verification/sources.sha256
```

For full verification on a Linux x86-64 host, fetch the pinned Mathlib objects
for the direct imports once and run a single clean verification pass (which
builds all 1,675 Lean modules plus the full-inventory audit module once, audits
all 9,286 named declarations, and runs [`scripts/compare.sh`](scripts/compare.sh)
with both Lean's default kernel and `con-ron --jobs=2 --verified`):

```sh
set -euo pipefail
source scripts/env.sh
mapfile -t imports < <(awk '
  $1=="import" && $2~/^Mathlib\./ {print $2}
  $1=="public" && $2=="import" && $3~/^Mathlib\./ {print $3}
' Challenge.lean Holstein/*.lean | sort -u)
lake exe cache get "${imports[@]}"
VERIFY_JOBS=3 ./scripts/verify.sh
```

On 28 December 2026 on an x86-64 Linux host, the single clean pass completed in
`1,697.51 s` (`1,448.83 s` isolated build and 9,286-declaration axiom audit +
`50.98 s` exports + `193.01 s` dual-kernel comparison, exit status `0`), with
both `con-ron --jobs=2 --verified` (`67,647` accepted declarations) and Lean's
default kernel accepting the identical exported solution, and
[`checks/export_audit.py`](checks/export_audit.py) confirming 15,028 matching
expression pairs across all problem definitions. See
[docs/Verification.md](docs/Verification.md) for measured timings, memory
statistics, export checksums, and input fingerprints.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex designed and
implemented the Lean proofs, independent finite diagnostics, verification
scripts, and documentation. All 1,675 Lean modules are self-contained here and
depend solely on Lean 4.36.0 and the nine pinned packages in
[lake-manifest.json](lake-manifest.json). The checks recorded here constitute a
local self-assessment rather than independent peer review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout (in the
JSON subset of YAML). The manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` to run a
mechanical preflight check once the repository is public.
