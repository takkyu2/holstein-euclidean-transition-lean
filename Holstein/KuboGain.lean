module

public import Holstein.KuboAtom

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Kubo

open Heat Flow Matrix Word
variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}
    {A B : Op (Ion K)} {x y : Site X} {e : Edge X} {b : Bool}

open Osc (ladder)
variable {I : Type} [Fintype I] {F P T : Op I}

theorem damp (q : Bnd P 1) (u : Vec I) : len (P *ᵥ u) ≤ len u :=
  (q.2 u).trans_eq (one_mul _)

theorem lift_estimate (p : Bnd P 1) (t : Bnd T 1) (b : Bool)
    (l : F * P = T * ((2 * sign b) • P + P * F)) (u : Vec I) :
    len (F *ᵥ (P *ᵥ u)) ≤ 2*len u + len (F *ᵥ u) := by
  rw [mulVec_mulVec,l,← mulVec_mulVec]
  refine (damp t _).trans ?_
  rw [Matrix.add_mulVec,smul_mulVec,← mulVec_mulVec]
  refine (len_add ..).trans (add_le_add ?_ (damp p _))
  rw [len_smul,abs_mul,sign_abs,mul_one,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (damp p _) (by norm_num)

theorem energy_gain (p : Bnd P 1) (t : Bnd T 1) (b : Bool)
    (l : F * P = T * ((2 * sign b) • P + P * F)) (u : Vec I) :
    ev u (Pᵀ * ((2*sign b) • (Fᵀ * P + P * F))) ≤ 6*mass u + 2*mass (F *ᵥ u) := by
  rw [Matrix.mul_smul,ev_smul,mul_add,← Matrix.mul_assoc,ev_add,ev_mul,ev_mul,transpose_mul,
    transpose_transpose,transpose_transpose,← mulVec_mulVec,← mulVec_mulVec]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,sign_abs,mul_one,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    ((cs ..).trans (mul_le_mul (lift_estimate p t b l u) (damp p u)
      (len_nonneg _) (by have := len_nonneg u;have := len_nonneg (F *ᵥ u);positivity)))
    ((cs ..).trans (mul_le_mul (damp p u) (damp p (F *ᵥ u))
      (len_nonneg _) (len_nonneg _)))) (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [← len_sq,← len_sq (F *ᵥ u)]
  nlinarith only [sq_nonneg (len u - len (F *ᵥ u))]

theorem loc_scale (x : Site X) (q : ℝ) (A : Op (Ion K)) :
    loc x (q • A) = q • loc x A := by
  ext i j
  simp only [loc,embed,of_apply,Matrix.smul_apply]
  split <;> simp

theorem site_gain (b : Bool) (x : Site X) (u : Vec (Basis X K)) :
    ev u (loc x ((sitePair b K)ᵀ * br (diagonal atom) (sitePair b K))) ≤
      6*mass u + 2*mass (loc x (ladder K) *ᵥ u) := by
  have l := congrArg (loc x) (lower_shift b K)
  simp only [loc_mul,loc_add,loc_scale] at l
  rw [atom_comm,loc_mul,← loc_T,loc_scale,loc_add,loc_mul,loc_mul,← loc_T]
  exact energy_gain ((site_norm b K).loc' x) ((trim_norm K).loc' x) b l u

end Kubo
end HH
