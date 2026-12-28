# Mathematical Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proof](../Solution.lean) · [Module map](Modules.md) ·
[Verification](Verification.md) · [Finite diagnostics](../checks/README.md)

This guide summarizes the mathematical architecture proving
[`HH.euclidean_transition`](../Solution.lean#L13) directly from the
finite-section definitions in [`Challenge.lean`](../Challenge.lean) and
[`Holstein/Specification.lean`](../Holstein/Specification.lean).

## 1. Displaced oscillator basis, lattice CAR, and full-Fock cutoff removal

At each electronic site $i = (x, \alpha, j)$ on
$`\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^d \times \mathbb{Z}_2 \times \mathbb{Z}_m`$
($d \in \lbrace 2, 3 \rbrace$, $V = 2 m L^d$), setting $U = g = \omega = 1$,
$Q_i = n_{i\uparrow} + n_{i\downarrow} - 1$, and $X_i = b_i + b_i^\dagger$, the
local atomic Hamiltonian completes the square:

$$
h_i^{\mathrm{orig}}
  = b_i^\dagger b_i + Q_i X_i
    + \bigl(n_{i\uparrow} - \tfrac{1}{2}\bigr)\bigl(n_{i\downarrow} - \tfrac{1}{2}\bigr)
    + \tfrac{3}{4}
  = (b_i^\dagger + Q_i)(b_i + Q_i) + \tfrac{1}{2}(1 - Q_i^2).
$$

Empty ($Q_i = -1$) and doubly occupied ($Q_i = +1$) sites have atomic ground
energy $0$, while singly occupied sites ($Q_i = 0$) cost $1/2$. In the
charge-conditional displaced number basis, the unit displacement matrices have
entries

$$
W_{jn} = \frac{e^{-1/2} p_j(n)}{\sqrt{j!\, n!}},
\qquad
p_0(n) = 1,
\quad
p_{j+1}(n) = n\, p_j(n - 1) - p_j(n),
$$

with reflected entries $(-1)^{j+n} W_{jn}$. The physical (undressed) on-site
singlet pair annihilator $d_i = c_{i\downarrow} c_{i\uparrow}$ couples the
displaced doubly occupied and empty vacua through the unrestricted intermediate
oscillator overlap `pairW j k` ($\sum_{n=0}^\infty W_{jn}^{(-)} W_{kn}^{(+)}$),
whose vacuum-to-vacuum entry is $e^{-2}$
([`Holstein/Fock01.lean`](../Holstein/Fock01.lean),
[`Holstein/Fock02.lean`](../Holstein/Fock02.lean)).

Ordering sublattice $A$ forward and sublattice $B$ backward produces exact
canonical anticommutation relations (`LatticeCAR`), verifying that even local
operators commute with the Jordan–Wigner parity string away from endpoints
([`Holstein/Fock04.lean`](../Holstein/Fock04.lean),
[`Holstein/Fock09.lean`](../Holstein/Fock09.lean)). On every graph with degree
budget $D$, spectral reconstruction in the untruncated Fock space
([`Holstein/Fock08.lean`](../Holstein/Fock08.lean),
[`Holstein/Fock09.lean`](../Holstein/Fock09.lean)) builds an orthonormal
eigenbasis in every fixed-charge sector with square-summable atomic energy
tails, proving eigenframe independence of cutoff-removed Gibbs expectations
(`Heat.ThermalValidity`, `Spectrum.CompleteGibbs`) and exact finite-volume
thermodynamics $P_L'(\mu) = \langle Q/V \rangle$,
$n_L'(\mu) = \beta V\,\mathrm{Var}(Q/V) > 0$ (`Heat.FiniteThermodynamics`).

On the decorated tori ($L \ge 3$), complex Peierls bond phases
$e^{\pm \mathrm{i} s A_e / 2}$ yield finite-cutoff traces `cutFlux` that
converge locally uniformly on $\mathbb{C}$ to an entire, even function
`crystalZ` strictly positive on $\mathbb{R}$, certifying that finite-cutoff
free-energy curvatures converge to the genuine second derivative `response`
([`Holstein/CertifyFlux.lean`](../Holstein/CertifyFlux.lean),
[`Holstein/CertifyTori.lean`](../Holstein/CertifyTori.lean)).

At second order in $t$, summing over all two-oscillator intermediate states
$(n_1, n_2) \in \mathbb{N}^2$ with denominator $1 + n_1 + n_2$ yields the
backtracking and pair-transfer constants

$$
C_+ = \frac{1 - e^{-2}}{2},
\qquad
C_- = \frac{e^{-2}(1 - e^{-2})}{2},
\qquad
\Delta = \frac{C_+}{C_-} = e^2,
$$

and the effective pseudospin operator
$S(f) = C_- \sum_{\lbrace i, j \rbrace} [\Delta(Z_i Z_j - 1) - 2(\sigma_i^+ \sigma_j^- + \sigma_i^- \sigma_j^+)] - f \sum_i Z_i$,
with volume-uniform free-energy comparison proved via local Schrieffer–Wolff
interpolation ([`Holstein/Rotate01.lean`](../Holstein/Rotate01.lean),
[`Holstein/Rotate02.lean`](../Holstein/Rotate02.lean),
[`Holstein/Uniform.lean`](../Holstein/Uniform.lean)).

## 2. Single-cell two-disk variational problem and branch selection

Inside one complete bipartite $K_{m,m}$ cell with $\tau = c / (m C_-)$,
representing each sublattice in its total-spin and axial-spin multiplet basis
reduces the large $m$ spin free energy to the two-disk variational problem
(with Bloch vectors $A = (x, p)$ and $B' = (y, q)$, $p, q \ge 0$,
$r = \lvert A \rvert \le 1$, $s = \lvert B' \rvert \le 1$, and binary entropy
$`S(r) = H_2((1 + r)/2)`$):

$$
f_h(A, B') = \Delta x y - p q - h(x + y) - \frac{S(r) + S(s)}{c}.
$$

For $c \ge 10^6$ ([`Holstein/UnitZ.lean`](../Holstein/UnitZ.lean),
[`Holstein/Radial.lean`](../Holstein/Radial.lean),
[`Holstein/Exclude.lean`](../Holstein/Exclude.lean)), any asymmetric transverse
stationary candidate ($w > 1$ for the ratio of field magnitude to length)
satisfies $Z = h^2 / (\Delta^2 - 1) = H_0(w)$ where
$H_0(w) = [b_0 T(a_0) - a_0 T(b_0)] / [c^2(a_0 - b_0)]$, $a_0 = c w$,
$b_0 = c/w$, and $T(y) = X(y)^2$ for $y(X) = X / \tanh X$. Proving
$T'''(y) > 0$ implies strict convexity of $T'$ and hence $H_0'(w) > 0$,
yielding an admissible nearby variation with strictly negative directional
derivative $\Phi'(w) < 0$ and excluding all third branches.

Consequently, on $h \in [0, \Delta - 1/32]$ the exact minimizers are solely
the two axial checkerboard poles $(p_1(h), 0), (p_2(h), 0)$ for $h \le H$,
the symmetric transverse latitude $(h/(\Delta + 1), \sqrt{R_{\ast}^2 - (h/(\Delta + 1))^2})$
($`R_{\ast} = \tanh(c R_{\ast}) \in (1023/1024, 1)`$) for $h \ge H$, and precisely their
union at the unique crossing $H \in (\sqrt{\Delta^2 - 1}, \sqrt{\Delta^2 - 1} + 4/c)$
([`Holstein/CellSelection.lean`](../Holstein/CellSelection.lean),
[`Holstein/ShiftZ.lean`](../Holstein/ShiftZ.lean)). At $H$, the branch slopes
are $-2z$ and $-2v$ with $z \in [0, e^{-c/32}]$, $v = H/(\Delta + 1)$,
$v - z \in [4/5, 9/10]$, and intercell bond deficits satisfy $K_0 = 2 c \rho^2 > c/5$,
$P_{CS} \ge 2 K_0$, and opposite-CDW deficit $4 c \Delta w_C^2 \ge K_0$.

## 3. Exact angular identity, matched intercell labels, and odd-period seam trees

To preserve full microscopic control across the crossing without discarding
signs or truncating cell interactions, each cell $x$ is assigned a color
$a_x \in \lbrace +, -, S \rbrace$ and discrete angle $\theta_x$ on a $2N$-point
grid ($`N > 2(m + 1)`$). Using charge-conserving zero-mode projectors
$M_+, M_-, M_S$ and bare-pair Fourier harmonics $B_{S, \pm n}$ up to order $2m$,
the finite-cutoff grand-canonical partition function admits an exact finite-sum
representation ([`Holstein/PeriodBody.lean`](../Holstein/PeriodBody.lean)):

$$
Z_{L, K}(\lambda h)
  = \sum_{a, \theta} T(a, \theta)
    \prod_x \frac{Z_m^{\mathrm{sp}}(h_d(m))\, \pi_{a_x} \exp(u q_{a_x})}{2N},
\qquad
h = h_d(m) + \frac{\ell}{c m q_{\ast}}.
$$

On bounded graphs, intercell bonds share a single matched orbital index at both
ends ([`Holstein/Draws.lean`](../Holstein/Draws.lean),
[`Holstein/OneList.lean`](../Holstein/OneList.lean),
[`Holstein/PortJoint.lean`](../Holstein/PortJoint.lean)); permutation symmetry
inside the isolated cell bounds repeated-index probabilities by $\binom{j}{2}/m$,
and ordered-product estimates reduce time-ordered traces to static moments
([`Holstein/MeshLimit.lean`](../Holstein/MeshLimit.lean)), yielding
$T(a, \theta) \to \exp(\sum_e L_e)$ uniformly on compact graph catalogues.

To pass from finite graphs to exponentially small signed cluster weights
$\lvert w(C) \rvert \le r_{\ast}^{\lvert C \rvert}$ ($r_{\ast} = \tfrac{1}{2} 10^{-12} e^{-c/20}$)
on **every integer period** $L \ge 600$ (including odd $L$), cells are colored
by the parity of the oblique height ([`Holstein/SeamHeight.lean`](../Holstein/SeamHeight.lean),
[`Holstein/SeamBand.lean`](../Holstein/SeamBand.lean),
[`Holstein/SeamCodes.lean`](../Holstein/SeamCodes.lean)):

$$
n_s(x) = (x_1 + 3 x_2 + 7 x_3 + 80 s) \bmod L,
\qquad
s \in \lbrace 0, \dots, 5 \rbrace
$$

(omitting $7 x_3$ in 2D). On odd tori, monochromatic edges occur only across
the wrap seam and form trees of at most 8 cells in 3D (4 in 2D), whereas on
even tori no monochromatic edges exist. Consequently, any real bond phase on
the monochromatic seam can be gauged away along paths of length at most 3
([`Holstein/SeamPotential.lean`](../Holstein/SeamPotential.lean)). Moving safe
disjoint star centers across the cut, applying complex bank-pairing
Cauchy–Schwarz ([`Holstein/FoldBound.lean`](../Holstein/FoldBound.lean)), and
removing external fermion strings by diagonal parity conjugation yields exact
factorization into doubled pieces of at most 8 cells
([`Holstein/ShardMixed.lean`](../Holstein/ShardMixed.lean),
[`Holstein/PhysicalPrecision.lean`](../Holstein/PhysicalPrecision.lean)). For
complex second differences in arbitrary real directions, three disjoint oblique
bands reconstruct all nine mixed increments ([`Holstein/BoughSlice.lean`](../Holstein/BoughSlice.lean),
[`Holstein/PrismAssemble.lean`](../Holstein/PrismAssemble.lean)).

## 4. Integrated-angle Pirogov–Sinai theory, pressure corner, and full field coverage

A deletion recursion on the signed cluster weights $w(C)$ proves strict
positivity of $f(\Lambda_L)$ and produces translation-covariant local site
scores $E_i$ with boundary Lipschitz variation
$\sum_{i \in D} \lvert E_i(\xi) - E_i(\xi') \rvert \le \lvert \partial D \rvert$.
For each color $a \in \lbrace +, -, S \rbrace$, constrained pressures $p_a$ are
defined over laws satisfying $\Pr(a_i \ne a) \le \delta_c = e^{-c/20}$ at every
cell, with angles integrated freely. Replacing translated domains and averaging
over relative $\pi$-rotations bounds regional free energies up to
$T_a \lvert \partial D \rvert$ without ever freezing a boundary phase, closing
a simultaneous contour induction in all three colors with interface rate
$\kappa = c/10$.

Subadditive box packing over all integer periods $L \ge 3$ proves existence of
the thermodynamic pressure limit
$P(\mu) = \lim_{L \to \infty} P_L(\mu) = \sup_{j \ge 3} (P_j(\mu) - 32 d \lvert t \rvert / j)$
([`Holstein/Bulk.lean`](../Holstein/Bulk.lean)). Sending $K \to \infty$ at each
fixed torus and then $L \to \infty$ produces the unique non-differentiable
corner $\mu_{\ast} = \lambda h_{\mathrm{tr}}$ with one-sided densities $a, b$
satisfying $b - a \ge 799/1000$ and
$\lvert (b - a) - \sqrt{\Delta^2 - 1}/(\Delta + 1) \rvert \le 4 e^{-c/20} + e^{-c/32} + 4/[c(\Delta + 1)]$
([`Holstein/CornerTheorem.lean`](../Holstein/CornerTheorem.lean),
[`Holstein/JumpError.lean`](../Holstein/JumpError.lean)). Convexity and strict
finite-volume monotonicity pin every inverse density on compact subintervals
$[p, q] \subset (a, b)$ to $\mu_{\ast}$ with diverging compressibility
([`Holstein/DensityPin.lean`](../Holstein/DensityPin.lean)), while a local
vacancy-transfer trace test rules out band saturation across
$(h_{\mathrm{tr}}, \bar{h}]$ ([`Holstein/VacDoped.lean`](../Holstein/VacDoped.lean)).

Away from $\ell_{\ast}$, a periodic simultaneous disagreement bound
$\Pr(\text{prescribed color mismatches on } U) \le e^{-\kappa \lvert U \rvert}$
([`Holstein/WallPeriodic.lean`](../Holstein/WallPeriodic.lean)) combines with a
compactness and recentering cover ([`Holstein/TiltChoice.lean`](../Holstein/TiltChoice.lean),
[`Holstein/WideChart.lean`](../Holstein/WideChart.lean),
[`Holstein/WideOrder.lean`](../Holstein/WideOrder.lean)) to cover the entire
left interval $[0, h_{\mathrm{tr}})$ and right interval $(h_{\mathrm{tr}}, \bar{h}]$
at one fixed choice of $(m, t, \beta)$.

## 5. Electronic, displacement, sitewise, and charge-side phase responses

Thinning the signed cluster perturbation into a positive marked-cell expansion
and bounding chains of marked/minority star covers gives a connectivity bound
$\le 3 e^{-r/4}$ at any fixed field away from $h_{\mathrm{tr}}$. Exact angular
readouts $C_{xy} = w_C^2 \mathbb{E}(\sigma_x \sigma_y)$ and
$G_{xy} = (e^{-2} \rho / 2)^2 \mathbb{E} \cos(\theta_x - \theta_y)$ then give
$C_{xy} \ge 6/25$ and $\lvert G_{xy} \rvert \le e^{-r/4}$ on $[0, h_{\mathrm{tr}})$,
and $\lvert C_{xy} \rvert \le 3 e^{-r/4}$ on $(h_{\mathrm{tr}}, \bar{h}]$.

For the unbounded staggered oscillator displacement $\mathcal{X}$, writing
$\mathcal{X} = A + A^\dagger - 2\overline{C}$ in the displaced basis gives
$\lVert \mathcal{X} w \rVert^2 \ge 2 \lVert \overline{C} w \rVert^2 - 8 \langle w, E w \rangle / V$;
controlling the atomic energy expectation and energy-clipped cutoff limit
proves $\langle \mathcal{X}^2 \rangle \ge 2/5$ on the checkerboard side
([`Holstein/OscLadder.lean`](../Holstein/OscLadder.lean),
[`Holstein/OscClip.lean`](../Holstein/OscClip.lean)).

To resolve individual physical sites $i \in x$, $j \in y$ without falsely
assuming single-cell permutation symmetry, an entrywise $1 + t$ weight on
down-electron transitions yields the exact four-term finite-difference formula
$M_{ij} = (2m/t)^2 b_{\mathrm{el}}^2 [J(i,j) - J(i,-) - J(-,j) + J(-,-)]$;
localizing symmetries on disconnected components yields
$\lvert M_{ij} \rvert \le A_{m,t} e^{-r/4}$ on the left and
$\lvert M_{ij} - M_{i'j'} \rvert \le A_{m,t} e^{-r/4}$ on the right
([`Holstein/LensPhysical.lean`](../Holstein/LensPhysical.lean),
[`Holstein/LensSites.lean`](../Holstein/LensSites.lean)).

On the checkerboard side, placing complex sources on two bonds across an
oblique cut yields exponential decay of mixed phase Hessian entries
$\lvert T_{ef} \rvert \le C e^{-r(e,f)/4}$; gauge invariance $T \nabla p = 0$
and row-sum cancellation prove vanishing winding and flat-profile stiffnesses
([`Holstein/WideWeak.lean`](../Holstein/WideWeak.lean)), while symmetry of
polarized envelopes sharpens transverse-wave response to
$\lvert R_L(F) \rvert \le A(h)(4 k^2 + 4 e^{-L/32})$
([`Holstein/WardSecond.lean`](../Holstein/WardSecond.lean),
[`Holstein/PolarRates.lean`](../Holstein/PolarRates.lean)).

## 6. Exact $4\pi$ periodicity, positive cosine lift, multiscale sign elimination, and 3D ODLRO

On the pairing side $(h_{\mathrm{tr}}, \bar{h}]$, the single-electron hopping
phase has period $4\pi$ in the pair variable. On each marked component $C$,
splitting the incident bond field into a root-integrated gradient $P_C F$ plus
a smooth $2\pi$-periodic remainder $q_C(F) = P_C F + \psi(F - P_C F)$ preserves
exact $2\pi$ site-gradient periodicity while agreeing identically with $F$ on a
neighborhood of zero external field.

Using $\alpha_0 = 1001/1000$, $k_0 = \alpha_0 K$, and
$\eta(x) = x - \sin(x)/\alpha_0$, completing the square lifts the cosine weight
into an exact positive Gaussian integral over real variables and integer bond
windings:

$$
e^{-K(1 - \cos x)}
  = e^{-C_K(x)} \sqrt{K} \int_{\mathbb{R}} e^{-K G(v) - k_0(x - v)^2 / 2}\,\mathrm{d}v.
$$

Decomposing integer edge fields into localized plaquette-circulation
representatives, harmonic winding sectors $W(w) = 2\pi w / L$, and pinned
integer gradients unfolds the real variables. Integrating out localized
circulation and displaced-center sign pairs inductively over disjoint
geometrically growing shells ($6n$ layers per rank $n$ core, controlling
harmonic decay and mixed increments via the integral midpoint inequality) keeps
the effective real energy uniformly convex with chord bounds between
$15 k_0 / 16$ and $17 k_0 / 16$ on gradients, up to a locally removable
non-gradient penalty.

Testing against a small external field $a F$ without differentiating an
infinite defect series gives
$(1 + a^2 (15 k_0/32) \lVert \Pi F \rVert^2) Z_{L,K}(a F) \le (1 + 6 a^2 \lVert F \rVert^2) Z_{L,K}(0)$,
certifying $Q_L(F) \ge (\lambda/6) I(F)$ for every transverse profile $F$ and
$\Upsilon_{L,a} \ge \lambda/6$ in both 2D and 3D
([`Holstein/KeelCycle.lean`](../Holstein/KeelCycle.lean)). In 3D, an explicit
dyadic spreading flow of norm $\le 30$ controls the dipole moment-generating
function, proving $\mathbb{E}\cos(\theta_x - \theta_y) \ge 1/2$, hence
$G_{xy} \ge B/2$, $\langle D^\dagger D \rangle \ge B/4$, and sitewise
$M_{ij} \ge B/4$ at large separation
([`Holstein/KeelOrder.lean`](../Holstein/KeelOrder.lean),
[`Holstein/DirectThree.lean`](../Holstein/DirectThree.lean)).

## 7. 2D relative multiscale dipole bounds and Mermin–Wagner upper envelope

In 2D, any fixed additive error overwhelms the decaying algebraic correlation
at large distance, and nonzero winding sectors have $O(1)$ energy.
[`Holstein/DrumPlane.lean`](../Holstein/DrumPlane.lean),
[`Holstein/DrumContract.lean`](../Holstein/DrumContract.lean),
[`Holstein/DrumPower.lean`](../Holstein/DrumPower.lean), and
[`Holstein/DrumHigh.lean`](../Holstein/DrumHigh.lean) carry a **relative**
variance contraction
$\mathrm{Var}(P_j(e^{\mathrm{i}\langle D, \cdot \rangle} H)) \le (3/5)\,\mathbb{E}\lvert H \rvert^2$
across a hierarchy of common-translated dipole averages at dyadic scales
$s_n = 2^{1024 n}$, tracking a local defect-proximity reserve so both the mean
and $L^2$ norm remain locked to the same scale $m_n \ge 2^{-n}$. Shifting
winding sectors by harmonic-adjusted local representatives bounded by
$(65/64)\lVert w \rVert^2$ keeps all nonzero windings inside the relative
budget, yielding a lifted correlation lower bound $d_r / 4$ where
$d_r = (1 + r)^{-1/1024}$. When removing auxiliary cosine bonds on inactive
cells, a $\pi$-rotation on disconnected inactive components cancels their
defect identically, leaving only the exponentially small connection error
$2 \cdot 3 e^{-r/4} \le d_r / 20$ and proving
$\mathbb{E}\cos(\theta_x - \theta_y) \ge d_r / 8$, hence
$G_{xy} \ge (B/8) d_r$ for $r \ge 10^4$ and sitewise
$M_{ij} \ge (B/16) d_r$ at large separation.

Independently, conjugating the finite-cutoff Hamiltonian by
$\exp(\sum_i p_i Q_i)$ with logarithmic cell profile
$p_i = \nu \log(1 + \min(r(x, \mathrm{cell}(i)), r(x, y)))$ and
$\nu = (2 + 2048 \beta t m)^{-1} > 0$ yields the cutoff- and
$\mu$-uniform upper bound $\lvert M_{ij} \rvert \le e^\nu (1 + r)^{-\nu}$ on
every 2D torus $L \ge 3$ and, by shell summation, the operator inequality
$0 \le M \le 32 V e^\nu (1 + L)^{-\nu} \mathbf{1}$ ruling out macroscopic pair
condensation in any mode ([`Holstein/PlaneLimit.lean`](../Holstein/PlaneLimit.lean),
[`Holstein/PlanarUpper.lean`](../Holstein/PlanarUpper.lean)).

## 8. Static pair susceptibility and three-way uniqueness of the transition boundary

For the spatially uniform bare pair operator $D = V^{-1} \sum_i d_i$, the
weighted tangent inequality on Boltzmann weights $p_i^{1-s} p_j^s$ and exact
displaced-oscillator overlap recurrences for $[H_{\mathrm{atom}}, d_i]$ bound
the finite-cutoff imaginary-time integrand from below by
$F_K(0) - (2 + \beta C_{\ast})/V$ with $C_{\ast}$ independent of $K$ and $L$, while
convexity of the exponential yields the chord upper bound
$F_K(s) \le F_K(0) + 2/V$ ([`Holstein/KuboLimit.lean`](../Holstein/KuboLimit.lean),
[`Holstein/KuboChord.lean`](../Holstein/KuboChord.lean),
[`Holstein/KuboUniform.lean`](../Holstein/KuboUniform.lean)). Removing the
cutoff by dominated convergence gives, for all $L \ge 3$ and all $\mu \in \mathbb{R}$,

$$
\lvert \chi_L - \beta S_L \rvert \le \beta(2 + \beta C_{\ast}),
\qquad
0 \le \chi_L \le \beta(S_L + 2).
$$

On the checkerboard side, summing $e^{-r/4} \le \prod_{a=1}^d e^{-r_a/(4d)}$
gives $S_L \le K_{d,m} = 2m(1 + 8d)^d$ and hence bounded $\chi_L$
([`Holstein/PairMass.lean`](../Holstein/PairMass.lean),
[`Holstein/PairCeiling.lean`](../Holstein/PairCeiling.lean)). On the pairing
side, $S_L \to \infty$ (extensively in 3D with $S_L \ge V B / 4$, and
subextensively in 2D via $S_L \ge 2m [(B/8) L^2 d_L - C_{\mathrm{near}}]$)
implies $\chi_L \to \infty$ and $\chi_L / (\beta S_L) \to 1$, with
$\chi_L \ge \beta V B / 8$ in 3D and $\chi_L / (\beta V) \to 0$ uniformly over
all $\mu$ in 2D ([`Holstein/PairSignal.lean`](../Holstein/PairSignal.lean),
[`Holstein/PairVolume.lean`](../Holstein/PairVolume.lean),
[`Holstein/PlaneScaling.lean`](../Holstein/PlaneScaling.lean)). Mutual
exclusivity of vanishing versus positive stiffness and of bounded versus
divergent $\chi_L$ establishes `UniqueBoundary` at the same pressure corner
$h_{\mathrm{tr}}$ ([`Holstein/DirectBoundary.lean`](../Holstein/DirectBoundary.lean),
[`Holstein/DirectComplete.lean`](../Holstein/DirectComplete.lean)).
