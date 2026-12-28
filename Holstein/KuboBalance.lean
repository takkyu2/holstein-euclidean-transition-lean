module

public import Holstein.KuboEdge

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Kubo

open Heat Flow Matrix Word
variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}
    {A B : Op (Ion K)} {x y : Site X} {e : Edge X} {b : Bool}

theorem kin_bound (z : Rows w D) (K : ℕ) :
    Bnd (reaction (kinetic K w) (whole X (pairOp K))) (128*D*vol X) := by
  simp only [reaction,kinetic,br_sumL,br_smulL,br_sumR,br_smulR]
  refine (Bnd.sum (s:=univ) fun e _ => (edge_bound e K).smul (w e)).mono ?_
  simp only [abs_of_nonneg (z.1 _),← Finset.sum_mul]
  unfold vol
  linarith only [z.total]

theorem field_bound (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) :
    Bnd (reaction (diagonal total) (whole X (pairOp K))) (vol X*4) := by
  have h : Bnd (diagonal (charge : Ion K → ℝ)) 1 := Bnd.diag zero_le_one charge_box
  have q : diagonal (total : Basis X K → ℝ) = whole X (diagonal charge) :=
    (total_diag X charge).symm
  rw [q,reaction_br]
  exact whole_bound ((comm_bound (pair_bound K).T
    (comm_bound h (pair_bound K))).mono (by norm_num)) X

def expense (D t μ : ℝ) := 128*D*|t| + 4*|μ|

theorem remainder_bound (z : Rows w D) (K : ℕ) (t μ : ℝ) :
    Bnd (reaction (HH.remainder K w t μ) (whole X (pairOp K))) (expense D t μ*vol X) := by
  have a {I : Type} [Fintype I] (H F P : Op I) (t μ : ℝ) :
      reaction (t • H + μ • F) P = t • reaction H P + μ • reaction F P := by
    have j (H F P : Op I) : br (H+F) P = br H P + br F P := by
      simp only [br,add_mul,mul_add];abel
    have k (H F P : Op I) : br P (H+F) = br P H + br P F := by
      simp only [br,add_mul,mul_add];abel
    simp only [reaction,j,k,br_smulL,br_smulR]
  rw [HH.remainder,a]
  exact (((kin_bound z K).smul _).add ((field_bound X K).smul _)).mono
    (le_of_eq (by unfold expense;ring))

theorem balance (z : Rows w D) (t μ : ℝ) (u : Vec (Basis X K)) (h : mass u = 1) :
    ev u (reaction (ham K w t μ) (whole X (pairOp K))) ≤
      (12+expense D t μ)*vol X + 4*cost u := by
  have s := (abs_le.mp ((remainder_bound z K t μ).expect u)).1
  have q := total_gain u
  rw [h,mul_one] at s q
  rw [energy_sum,reaction,br_subL,br_sub,ev_sub]
  unfold reaction at s q
  linarith only [s,q]

def budgetPrice (D t μ β : ℝ) := 12 + expense D t μ + 4*Osc.smallness D t μ β

theorem paid [Nonempty X] (z : Budget w D) (s : Resolves (ham K w t μ) U)
    (b : 2 ≤ β) :
    Heat.average (ham K w t μ) U β (fun i =>
      ev (U i) (reaction (ham K w t μ) (whole X (pairOp K)))) ≤ budgetPrice D t μ β * vol X := by
  refine (av_le _ _ _ (fun i => balance z.2.1 t μ (U i) (s.1.mass_eq i))).trans ?_
  rw [av_add,av_const,av_scale]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left (Osc.heat_cost z s b)
    (by norm_num : (0:ℝ) ≤ 4)) _).trans_eq ?_
  unfold allowance budgetPrice Osc.smallness
  ring

end Kubo
end HH
