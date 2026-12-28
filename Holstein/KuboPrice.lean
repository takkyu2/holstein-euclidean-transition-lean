module

public import Holstein.KuboBalance

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Kubo

open Heat Flow Matrix Word
variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}
    {A B : Op (Ion K)} {x y : Site X} {e : Edge X} {b : Bool}

variable [Nonempty X]

theorem normalized (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) :
    annihilate X K = (vol X)⁻¹ • whole X (pairOp K) := by
  rw [annihilate,size_sites]
  rfl

theorem normalized_comm (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (K : ℕ) :
    Bnd (br (annihilate X K)ᵀ (annihilate X K)) (2/vol X) := by
  have i := vol_pos X
  rw [normalized,transpose_smul,br_smulL,br_smulR,total_T,total_br]
  have t := whole_bound ((comm_bound (pair_bound K).T (pair_bound K)).mono
    (by norm_num : (1:ℝ)*1+1*1 ≤ 2)) X
  refine ((t.smul _).smul _).mono (le_of_eq ?_)
  rw [abs_of_pos (inv_pos.mpr i)]
  field_simp

theorem same_time (s : Resolves (ham K w t μ) U) (β : ℝ) :
    Heat.average (ham K w t μ) U β (fun i => ev (U i)
      (br (annihilate X K)ᵀ (annihilate X K))) ≤ 2/vol X := by
  refine le_trans ?_ (av_const (ham K w t μ) U β _).le
  exact av_le _ _ _ fun i => (abs_le.mp ((normalized_comm X K).expect (U i))).2.trans_eq
    (by rw [s.1.mass_eq,mul_one])

theorem normalized_gain (z : Budget w D) (s : Resolves (ham K w t μ) U)
    (b : 2 ≤ β) :
    Heat.average (ham K w t μ) U β (fun i =>
      ev (U i) (reaction (ham K w t μ) (annihilate X K))) ≤ budgetPrice D t μ β / vol X := by
  have p := vol_pos X
  simp only [normalized,reaction,transpose_smul,br_smulR,br_smulL,ev_smul,av_scale]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (paid z s b)
    (inv_nonneg.mpr p.le)) (inv_nonneg.mpr p.le)).trans_eq ?_
  field_simp

omit [DecidableEq X] [Nonempty X] in
theorem nonnegative (z : Budget w D) (b : 2 ≤ β) (t μ : ℝ) : 0 ≤ budgetPrice D t μ β := by
  have i := zero_le_one.trans z.1
  have j : 0 < β := by linarith
  unfold budgetPrice expense Osc.smallness
  positivity

end Kubo
end HH
