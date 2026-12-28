module

public import Holstein.BoughShell
public import Holstein.BoughAdjust
public import Holstein.BoughBudget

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

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem toll_bound (D : Book ρ₀) (i : E) :
    ‖toll g D z (fun j => (x j:ℂ)) i‖ ≤ limit D := by
  rw [toll,price_real,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]
  have a := (neg_le_abs _).trans (ordinary_bound D (z (g i).1).color (z (g i).2).color (x i))
  exact (exp_le_exp.mpr (show _ ≤ 50000 * budget D by linarith only [a,budget_ge D])).trans
    (le_add_of_nonneg_right (by norm_num))

variable {R T : Finset V} (p : V → ℝ)
    (a : ∀ i, (z i).angle = 0)
    (k : ∀ i ∈ touch g R, p (g i).1 - p (g i).2 = x i)
include a k in
theorem mount (b : noBoth g R) (s : T ⊆ R)
    (v : Valid g S (pose p z)) :
    let Y := touch g (A ∪ R)
    let t := toll g S.D z (fun i => (x i:ℂ))
    bare g (A ∪ T) S z (fun i => (x i:ℂ)) =
      draw g (A ∪ T) Y S (pose p z) (stay g x p) *
        ((∏ i ∈ Y, fee g A S (pose p z) t i) *
          ∏ j ∈ R, step g A S (pose p z) j (Fold.bit T j)) := by
  intro Y t
  have e : touch g R ⊆ Y := touch_sub _ subset_union_right
  have u : touch g (A ∪ T) ⊆ Y := touch_sub _ (union_subset_union (Subset.refl _) s)
  have d (i) (h : i ∈ Y \ touch g (A ∪ T)) : stay g x p i = 0 := by
    have y : i ∈ touch g R := by
      have m := mem_sdiff.mp h
      rw [show Y = touch g A ∪ touch g R from touch_add ..] at m
      exact (mem_union.mp m.1).resolve_left fun w => m.2 (touch_sub _ subset_union_left w)
    simp [stay,k i y]
  rw [adjust g A Y S (pose p z) b s e v t (fun i j => pay g S z x p a i (k i j)),
    bare,due,reposition g _ _ S z x p,restore g _ Y S (pose p z) (stay g x p) v u _ d]

end Bough
end HH
