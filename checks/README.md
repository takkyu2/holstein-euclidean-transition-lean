# Independent Finite Diagnostics and Audit Utilities

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proof](../Solution.lean) · [Proof guide](../docs/Proof.md) ·
[Module map](../docs/Modules.md) · [Verification](../docs/Verification.md)

The programs in `checks/` are completely separate from the Lean proof of
`HH.euclidean_transition`. None supplies a premise, parameter bound, or witness
to Lean. The `.out` files record captured standard outputs from the Linux
x86-64 reference environment (Python 3.12.3, NumPy 1.26.4, SciPy 1.11.4,
single-threaded BLAS via `source scripts/env.sh`). Where internal code or logs
use the shorthand `Z8` (matching the internal Lean namespace `HH.Z8`), it refers
to the periodic decorated Euclidean lattice family
$(\mathbb{Z}/L\mathbb{Z})^d \times \mathbb{Z}_2 \times \mathbb{Z}_m$.

## Lean audit and export-structure tools

* [`corner.lean`](corner.lean) ([`corner.out`](corner.out)): standalone Lean
  check auditing `HH.Z8.large_jump` and six supporting corner/seam theorems.
* [`export_audit.py`](export_audit.py) ([output](../docs/verification/export-audit.log)):
  standard-library auditor that verifies the SHA-256 digests of exported
  `Challenge.ndjson` and `Solution.ndjson`, walks all 305 auxiliary `HH`
  definitions reachable from the target type (15,028 structural expression
  pairs), confirms that `sorryAx` appears only in the challenge proof slot, and
  checks 36 key direct references inside the solution proof terms.

## Independent Python finite-system checks (34 scripts)

Run any diagnostic from the project root after `source scripts/env.sh` with
Python assertions enabled (do not pass `-O`).

| Script | Command | Seed | Reference output | Subject |
| --- | --- | ---: | --- | --- |
| [`cell.py`](cell.py) | `python3 -B checks/cell.py --precision 128 --c 32 128 1024 1000000` | none | [`cell.out`](cell.out) | Two-disk variational branches, crossing, slopes, and bond penalties |
| [`spin_count.py`](spin_count.py) | `python3 -B checks/spin_count.py --m 1 2 3 4 5 8 16 32 48` | none | [`spin_count.out`](spin_count.out) | Total-spin multiplet decomposition vs dense matrices for finite cells |
| [`thermal.py`](thermal.py) | `python3 -B checks/thermal.py` | none | [`thermal.out`](thermal.out) | Isolated-cell second-order heat trace, odd charge sectors, short time intervals |
| [`transfer.py`](transfer.py) | `python3 -B checks/transfer.py` | none | [`transfer.out`](transfer.out) | Second-order transfer matrices on ordinary and reflected links |
| [`edges.py`](edges.py) | `python3 -B checks/edges.py` | `20261227` | [`edges.out`](edges.out) | Two-hop signs, oscillator sums, and angle dependence |
| [`oscillator.py`](oscillator.py) | `python3 -B checks/oscillator.py` | none | [`oscillator.out`](oscillator.out) | Staggered oscillator displacement structure factor in bare vs displaced bases |
| [`kubo.py`](kubo.py) | `python3 -B checks/kubo.py` | none | [`kubo.out`](kubo.out) | Two-site cell with full oscillators ($K = 0 \dots 5$): bare pair susceptibility vs Fréchet derivative and double commutator |
| [`pair_block.py`](pair_block.py) | `python3 -B checks/pair_block.py` | none | [`pair_block.out`](pair_block.out) | Two-electron vacuum-to-pair trace summand on $d, m \in \lbrace 2, 3 \rbrace$, $L \in \lbrace 3, 4 \rbrace$ (occupation vs momentum basis) |
| [`packing.py`](packing.py) | `python3 -B checks/packing.py` | `20261226` | [`packing.out`](packing.out) | Periodic box packing, boundary counts, and fermionic sign cancellation |
| [`marks.py`](marks.py) | `python3 -B checks/marks.py` | `45261226` | [`marks.out`](marks.out) | Matched intercell orbital labels, collisions, and signed integrals |
| [`clock.py`](clock.py) | `python3 -B checks/clock.py --seed 6087319 --trials 256` | `6087319` | [`clock.out`](clock.out) | Imaginary-time dependence of collective operators and thermal double commutators |
| [`color.py`](color.py) | `python3 -B checks/color.py --seed 6031627 --words 128` | `6031627` | [`color.out`](color.out) | Bare pair powers and Fourier charge selection |
| [`port.py`](port.py) | `python3 -B checks/port.py` | none | [`port.out`](port.out) | Matched-label two-cell contractions vs independent-endpoint averaging error |
| [`fold.py`](fold.py) | `python3 -B checks/fold.py` | none | [`fold.out`](fold.out) | Signed reflections and coincident-endpoint channel multiplicities |
| [`cut_identity.py`](cut_identity.py) | `python3 -B checks/cut_identity.py` | none | [`cut_identity.out`](cut_identity.out) | Occupation-basis determinants, cut reflections, and alternating differences |
| [`period.py`](period.py) | `python3 -B checks/period.py` | none | [`period.out`](period.out) | Three-cell exact electronic trace vs $2N$-angle sum, rotations, and sublattice exchange |
| [`mask_readout.py`](mask_readout.py) | `python3 -B checks/mask_readout.py` | none | [`mask_readout.out`](mask_readout.out) | Three-color and first-harmonic charge and bare-pair readout identities |
| [`axial.py`](axial.py) | `python3 -B checks/axial.py` | none | [`axial.out`](axial.out) | Signed diagonal insertions for linear charge readout |
| [`tickets.py`](tickets.py) | `python3 -B checks/tickets.py` | none | [`tickets.out`](tickets.out) | Single-phase two-label weights and complex phase insertions |
| [`periodic_bound.py`](periodic_bound.py) | `python3 -B checks/periodic_bound.py` | none | [`periodic_bound.out`](periodic_bound.out) | Periodic boundary cost of prescribed mismatching edge sets |
| [`thinning.py`](thinning.py) | `python3 -B checks/thinning.py` | none | [`thinning.out`](thinning.out) | Positive resolution of signed cluster weights and disconnected cancellation |
| [`bloom.py`](bloom.py) | `python3 -B checks/bloom.py` | none | [`bloom.out`](bloom.out) | Exact rational verification of positive angle-dependent expansions |
| [`flux.py`](flux.py) | `python3 -B checks/flux.py` | none | [`flux.out`](flux.out) | Complex Peierls phases, winding curvature, and Duhamel expansion |
| [`currents.py`](currents.py) | `python3 -B checks/currents.py` | none | [`currents.out`](currents.out) | Two-bond phase sources, gradients, transverse waves, and mixed Hessians |
| [`gauge.py`](gauge.py) | `python3 -B checks/gauge.py` | none | [`gauge.out`](gauge.out) | 2D non-unitary charge conjugation and shell-sum cost bounds |
| [`wick.py`](wick.py) | `python3 -B checks/wick.py` | `4096` | [`wick.out`](wick.out) | Local $2\pi$-periodic extension preserving $4\pi$ single-electron phases |
| [`cosine.py`](cosine.py) | `python3 -B checks/cosine.py` | none | [`cosine.out`](cosine.out) | Exact real cosine Gaussian lift, central curvature, and periodic sums |
| [`cochains.py`](cochains.py) | `python3 -B checks/cochains.py` | `451207` | [`cochains.out`](cochains.out) | Integer plaquette vorticity and periodic cochain reconstruction |
| [`wave.py`](wave.py) | `python3 -B checks/wave.py` | `727418` | [`wave.out`](wave.out) | Real-variable integration, determinants, and discrete harmonic decay |
| [`roots.py`](roots.py) | `python3 -B checks/roots.py` | `805136` | [`roots.out`](roots.out) | Root relocation, overlapping integration domains, and displacement composition |
| [`winds.py`](winds.py) | `python3 -B checks/winds.py` | `629288` | [`winds.out`](winds.out) | Integer representative shifts and harmonic winding contributions |
| [`crest.py`](crest.py) | `python3 -B checks/crest.py` | none | [`crest.out`](crest.out) | Cosine-ring angular integrals, integer currents, and missing-bond normalization |
| [`plane.py`](plane.py) | `python3 -B checks/plane.py --sizes 4 6 10 --cut 12` | none | [`plane.out`](plane.out) | 2D Gaussian winding sums vs dual Poisson representation and disconnected auxiliary-bond cancellation |
| [`seam.py`](seam.py) | `python3 -B checks/seam.py` | none | [`seam.out`](seam.out) | Oblique height cut across $L \in \lbrace 600, 601, 602, 603, 997, 1024, 10001 \rbrace$ verifying tree components of size $\le 4$ (2D) and $\le 8$ (3D) |

## Highlighted diagnostic checks

* **Matched labels vs independent averaging ([`port.out`](port.out), [`marks.out`](marks.out)):**
  at $m = 2$, $c = 0.114$, $h = 6.83$, matched-label contractions match exact
  matrix contractions to $< 6.3 \times 10^{-16}$, whereas averaging the two
  endpoints independently produces errors of $\approx 0.492$ (ordinary link)
  and $\approx 0.528$ (reflected link) at third order.
* **Bare pair overlap vs premature truncation ([`kubo.out`](kubo.out)):**
  on a two-site cell at $U = g = \omega = 1$, $\beta = 3.25$, $t = 0.23$,
  $\mu = 0.11$ ($K = 0 \dots 5$), Fréchet derivatives and spectral logarithmic
  means agree to $< 3.4 \times 10^{-16}$; truncating the intermediate oscillator
  sum between the two single-electron annihilators introduces an error of
  $\approx 4.03 \times 10^{-4}$ even at $K = 5$.
* **2D winding sectors and disconnected auxiliary bonds ([`plane.out`](plane.out)):**
  for the free Gaussian model with $\kappa = 1/8$, retaining only zero winding
  overestimates the antipodal correlation by $\approx 98.4\%$ uniformly from
  $L = 16$ through $L = 1024$, confirming why all nonzero winding sectors are
  retained in the 2D proof. Exact integer enumeration on a four-angle $8 \times 8$
  test confirms zero change from auxiliary bonds on all 3,852 disconnected pairs.
* **Odd-period oblique seam trees ([`seam.out`](seam.out)):**
  exhaustive height scans in 2D and 3D through $L = 10001$ confirm that every
  monochromatic seam component on odd tori is a tree of at most 4 cells in 2D
  and 8 cells in 3D, whereas naive coordinate-sum parity leaves a monochromatic
  square at $L = 601$.
