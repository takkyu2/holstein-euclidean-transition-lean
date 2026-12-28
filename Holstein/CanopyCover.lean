module

public import Holstein.KeelTotal

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Canopy

open scoped ENNReal
open Gas Rail
variable {V I W : Type} [DecidableEq V] [Fintype I]
    {μ : I → ℝ≥0∞} {Y Z : I → Finset V}
    {A B C D : Finset V} {r s t : ℝ}
open scoped Classical

def Thin (μ : I → ℝ≥0∞) (Y : I → Finset V) (r : ℝ) :=
  ∀ C : Finset V, (∑ i with C ⊆ Y i, μ i) ≤ Rail.pos (-r*C.card) * ∑ i, μ i

theorem cover (μ : I → ℝ≥0∞) (e : I → Prop) (T : Finset W) (f : W → I → Prop)
    [DecidablePred e] [∀ w, DecidablePred (f w)]
    (a : ∀ i, e i → ∃ w ∈ T, f w i) :
    (∑ i with e i, μ i) ≤ ∑ w ∈ T, ∑ i with f w i, μ i := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  split
  · next h =>
    obtain ⟨w,t,k⟩ := a i h
    exact (show μ i = if f w i then μ i else 0 from (ite_eq_left k).symm).trans_le
      (single_le_sum (f:=fun x => if f x i then μ i else 0) (fun _ _ => bot_le) t)
  exact bot_le

omit [DecidableEq V] in
theorem powers (A : Finset V) : (A.powerset.card:ℝ≥0∞) ≤ Rail.pos A.card := by
  have j : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  rw [card_powerset,Rail.pos,← mul_one (A.card:ℝ),exp_nat_mul]
  simpa only [Nat.cast_pow,Nat.cast_ofNat,ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) j A.card)

theorem Thin.weaken (h : Thin μ Y r) (t : s ≤ r) : Thin μ Y s := fun C =>
  (h C).trans (mul_le_mul_of_nonneg_right (Rail.pos_mono
    (mul_le_mul_of_nonneg_right (neg_le_neg t) (Nat.cast_nonneg _))) bot_le)

end Canopy
end HH
