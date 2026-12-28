module

public import Holstein.DrumDeflect

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Wave
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {l j o : List E} {x y u v w : E} {a b c r s t k m R : ℝ}
    {U V W f g : E → ℝ} {P Q : E → ℝ≥0∞} {I J H : Submodule ℝ E}

variable {h : E → ℂ} {D : E}

theorem exchange (q : Fits j v w) (p : Profile I k (k/16) f U)
    (a : space j ≤ I) (b : Ready j U) (t : v ∈ I) (s : ‖D‖^2 ≤ k/10000)
    (d : ∀ y, h (y+w) = h y) (m : Cap h R) (x : E) (r : ℝ) :
    |r| * ‖avg j U (fun y => signal D y * h y) (x+w) -
      avg j U (fun y => signal D y * h y) (x-w)‖ ≤
    chord U x v + r^2/10 * (avg j U (fun y => ‖h y‖^2) (x+w) +
      avg j U (fun y => ‖h y‖^2) (x-w)) := by
  let A (y z : E) := pdf j U y (y+z)
  let B (y z : E) := A y z * ‖h (y+z)‖^2
  let C (y z : E) := A y z • (signal D (y+z) * h (y+z))
  let K := k*‖v‖^2
  let L (z : E) := r^2/10 * (B (x+w) z + B (x-w) z) +
    50/9 * (A (x+w) z + A (x-w) z - (2-3/20*K)*A x z) + K/20*A (x-w) z
  have i (y) : Integrable (A y) (plane j) := (b.pdf_int y).1
  have e (y) : ∫ z, A y z ∂plane j = 1 := (b.pdf_int y).2
  have u (y) : Integrable (B y) (plane j) := m.sq.weigh b y
  have o (y) : ∫ z, B y z ∂plane j = avg j U (fun y => ‖h y‖^2) y :=
    (b.expand m.sq.cont y).symm
  have l (y) : Integrable (C y) (plane j) := (m.twist D).weigh b y
  have c (y) : avg j U (fun y => signal D y*h y) y = ∫ z, C y z ∂plane j :=
    b.expand (m.twist D).cont y
  have u₁ := ((u (x+w)).add (u (x-w))).const_mul (r^2/10)
  have u₂ := (((i (x+w)).add (i (x-w))).sub ((i x).const_mul (2-3/20*K))).const_mul (50/9)
  have u₃ := (i (x-w)).const_mul (K/20)
  have u₄ : Integrable L (plane j) := (u₁.add u₂).add u₃
  rw [c,c,← integral_sub (l _) (l _),← Real.norm_eq_abs r,← norm_smul,← integral_smul]
  refine (norm_integral_le_of_norm_le u₄ (Eventually.of_forall fun z => ?_)).trans ?_
  · rw [norm_smul,Real.norm_eq_abs]
    exact q.sweep p a b.good t s d x z r
  unfold L
  erw [integral_add (u₁.add u₂) u₃,integral_add u₁ u₂,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_add (u _) (u _),
    integral_sub ((i _).add (i _)) ((i _).const_mul _),integral_add (i _) (i _),integral_const_mul]
  simp only [o,e,K]
  have y := (p.rigid le_rfl).bond v t x
  linarith only [y,mul_nonneg (by linarith only [p.strong] : 0 ≤ k) (sq_nonneg ‖v‖)]

theorem swing (p : Profile I k (k/16) f U) (a : space j ≤ I) (b : Ready j U)
    (t : space l ≤ I) (s : ‖D‖^2 ≤ k/10000) (d : Deflect l j h) (m : Cap h R) :
    Swing l U (avg j U (fun y => signal D y * h y)) (avg j U (fun y => ‖h y‖^2)) := by
  intro x v n r
  obtain ⟨w,q,g⟩ := d v n
  have i (F : E → ℂ) : avg j U F (x+w) = avg j U F (x+v) := by
    simpa only [show x+v+(w-v) = x+w by abel] using b.slip q.1 F (x+v)
  have u (F : E → ℂ) : avg j U F (x-w) = avg j U F (x-v) := by
    simpa only [show x-v + -(w-v) = x-w by abel] using b.slip ((space j).neg_mem q.1) F (x-v)
  have i' (F : E → ℝ) : avg j U F (x+w) = avg j U F (x+v) := by
    simpa only [show x+v+(w-v) = x+w by abel] using b.slip q.1 F (x+v)
  have u' (F : E → ℝ) : avg j U F (x-w) = avg j U F (x-v) := by
    simpa only [show x-v + -(w-v) = x-w by abel] using b.slip ((space j).neg_mem q.1) F (x-v)
  rw [← i,← u,← i',← u']
  exact exchange q p a b (t n) s g m x r

end Drum
end HH
