module

public import Holstein.SheetTrace
public import Holstein.DeckRare

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period
variable {ρ₀ : Option Bool} {N : ℕ} [NeZero N] {n : ℤ}
variable (S : Trial ρ₀) [NeZero S.m] (s : 2*(S.m+1) < N)
    {V : Type} [Fintype V] [DecidableEq V]

include s in
omit [NeZero S.m] in
theorem shifted (t : ℝ) (h : n ∈ modes S.m) (z : n ∈ modes 1)
    (a : Color) (i j : Basis (Fin S.m) S.K) :
    ∑ v : Tri.Dial N, character (t+Tri.arg v) n * Period.mark S a (t+Tri.arg v) i j =
      (2*N:ℂ) * complexify (slice S a n) i j := by
  have y (b : ℝ) (k : ℤ) : character b n * wave b k = wave b (k-n) := by
    rw [character,wave,wave,wave,← Complex.exp_add]
    congr 1
    push_cast
    ring
  have w (k : ℤ) (p : k ∈ modes S.m) : k-n ∈ modes (S.m+1) := by
    simp only [modes,mem_Icc] at *
    constructor <;> omega
  simp only [Period.mark,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,← mul_assoc,y]
  simp_rw [plus]
  rw [sum_comm]
  simp_rw [← sum_mul,← Finset.mul_sum]
  rw [sum_eq_single_of_mem n h]
  · rw [dial_sum _ s (w n h),ite_eq_left (sub_self _)]
    simp [wave]
  intro k f e
  rw [dial_sum _ s (w k f),ite_eq_right (sub_ne_zero.mpr e),mul_zero,zero_mul]

end Keel
end HH
