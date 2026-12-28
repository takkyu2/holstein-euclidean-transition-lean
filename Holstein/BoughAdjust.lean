module

public import Holstein.BoughSlot
public import Holstein.BoughTest

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Bough

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard
variable {ρ₀ : Option Bool}
variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)
variable (S : Trial ρ₀) (z : V → Sew.Tag) (q : E → ℂ) {U W : Finset E}
variable [Fintype E] {B : Finset V} (x : E → ℝ)

variable {R T : Finset V}
theorem fit (p : noBoth g R) (s : T ⊆ R) (h : touch g R ⊆ Y) :
    (∏ v ∈ R, step g A S z v (Fold.bit T v)) =
      ∏ i ∈ Y, if i ∈ touch g T \ touch g A then correction g S z i else 1 := by
  have b (v) : step g A S z v (Fold.bit T v) =
      if v ∈ T then ∏ i ∈ slot g A v, correction g S z i else 1 := by simp [Fold.bit,step]
  simp only [b]
  rw [prod_ite_mem,inter_eq_right.mpr s]
  have e (v : V) (u : v ∈ T) :
      (∏ i ∈ slot g A v, correction g S z i) =
        ∏ i ∈ Y, if i ∈ slot g A v then correction g S z i else 1 := by
    have a : slot g A v ⊆ Y :=
      sdiff_subset.trans ((touch_sub g (singleton_subset_iff.mpr (s u))).trans h)
    rw [prod_ite_mem,inter_eq_right.mpr a]
  rw [prod_congr rfl e,Finset.prod_comm]
  exact prod_congr rfl fun i _ => choices A S z p s i

theorem adjust (p : noBoth g R) (s : T ⊆ R) (h : touch g R ⊆ Y)
    (v : Valid g S z) (t : E → ℂ)
    (a : ∀ i ∈ touch g R, t i = (exp (-Shard.basic g S.D z i) : ℝ)) :
    (∏ i ∈ Y, fee g A S z t i) * (∏ j ∈ R, step g A S z j (Fold.bit T j)) =
      ∏ i ∈ Y, fee g (A ∪ T) S z t i := by
  rw [fit _ _ _ _ _ p s h,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases u : i ∈ touch g A
  · simp [fee,touch_add,u]
  by_cases w : i ∈ touch g T
  · simp [fee,touch_add,u,w,correction,a i (touch_sub g s w),v i]
  simp [fee,touch_add,u,w]

end Bough
end HH
