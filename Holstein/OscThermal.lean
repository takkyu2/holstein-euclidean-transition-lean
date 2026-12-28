module

public import Holstein.OscGibbs
public import Holstein.OscLower

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Osc

open Heat Flow Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}

def smallness (D t μ β : ℝ) := 4*(8*D*|t|+|μ|)+16/β

theorem heat_fraction (a : Budget w D) (s : Resolves (ham K w t μ) U)
    (b : 2 ≤ β) :
    (8/vol X) * Heat.average (ham K w t μ) U β (fun i => cost (U i)) ≤
      8*smallness D t μ β := by
  have h := vol_pos X
  refine (mul_le_mul_of_nonneg_left (heat_cost a s b) (by positivity : 0 ≤ 8/vol X)).trans_eq ?_
  unfold smallness allowance
  field_simp

theorem heat_lower (a : Budget w D) (s : Resolves (ham K w t μ) U)
    (b : 2 ≤ β) :
    2*Heat.average (ham K w t μ) U β (fun i => ev (U i) (diagonal fun x => stagger x ^2)) -
      8*smallness D t μ β ≤ motion w t β μ K := by
  rw [motion,gibbs (ham_sym ..) s]
  refine (sub_le_sub le_rfl (heat_fraction a s b)).trans ?_
  simp only [mean_diag]
  rw [← av_scale,← av_scale,← av_sub]
  exact av_le _ _ _ fun _ => raw_lower _

end Osc
end HH
