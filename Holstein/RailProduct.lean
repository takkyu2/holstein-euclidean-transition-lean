module

public import Holstein.TrunkRemove

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Rail

open scoped ENNReal
open Period Z8 Wave Glow Grove Trunk

theorem expand {α β : Type} [Fintype α] (f : α → β → ℝ≥0∞) :
    (∑' v : α → β, ∏ i, f i (v i)) = ∏ i, ∑' j, f i j := by
  revert f
  refine Fintype.induction_empty_option (P:=fun α [Fintype α] =>
    ∀ f : α → β → ℝ≥0∞, (∑' v : α → β, ∏ i, f i (v i)) = ∏ i, ∑' j, f i j) ?_ ?_ ?_ α
  · intro α γ _ e ih f
    let := Fintype.ofEquiv γ e.symm
    let E := e.arrowCongr (Equiv.refl β)
    rw [← E.tsum_eq,← e.prod_comp]
    refine Eq.trans (tsum_congr ?_) (ih (fun i => f (e i)))
    intro v
    symm
    refine Fintype.prod_equiv e _ _ fun i => ?_
    simp [E]
  · intro f
    rw [tsum_eq_single (fun x => PEmpty.elim x) (fun i h => (h (Subsingleton.elim _ _)).elim)]
    simp
  · intro α _ ih f
    let E := Equiv.piOptionEquivProd (β:=fun _ : Option α => β)
    rw [← E.symm.tsum_eq,tsum_prod',Fintype.prod_option]
    simp only [Fintype.prod_option]
    change (∑' j : β, ∑' v : α → β, f none j * ∏ i, f (some i) (v i)) = _
    simp_rw [ENNReal.tsum_mul_left,ih (fun i => f (some i)),ENNReal.tsum_mul_right]

def pos (t : ℝ) := ENNReal.ofReal (exp t)

theorem pos_add (s t : ℝ) : pos (s+t) = pos s * pos t := by
  rw [pos,pos,pos,exp_add,ENNReal.ofReal_mul (exp_pos _).le]

theorem pos_mono {s t : ℝ} (h : s ≤ t) : pos s ≤ pos t :=
  ENNReal.ofReal_le_ofReal (exp_le_exp.mpr h)

@[simp] theorem pos_zero : pos 0 = 1 := by simp [pos]

theorem pos_sum {α : Type} (A : Finset α) (f : α → ℝ) :
    pos (∑ i ∈ A, f i) = ∏ i ∈ A, pos (f i) := by
  unfold pos
  rw [Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]

end Rail
end HH
