module

public import Holstein.OscCharge

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Osc

open Heat Flow Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}

theorem vol_ge (X : Type) [Fintype X] [Nonempty X] : 1 ≤ vol X := by
  have g : 1 ≤ size X := by unfold size;exact_mod_cast Fintype.card_pos
  unfold vol
  linarith

theorem mode_bound (b : Bool) (v : Vec (Basis X K)) :
    mass (mode X b K *ᵥ v) ≤ cost v + mass v := by
  apply le_of_mul_le_mul_left _ (vol_pos X)
  refine (mode_mass b v).trans ?_
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left (cost_nonneg _) (vol_ge X))
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (vol_pos X).le
      (by split <;> simp)) (mass_nonneg _))

theorem coordinate_linear (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] :
    Linear (coordinate X) 16 := by
  refine ⟨by norm_num,fun _ _ h => same_coordinate h,fun k v => ?_⟩
  rw [coordinate,sub_mulVec,add_mulVec,smul_mulVec,sub_eq_add_neg]
  have a : Bnd (diagonal (stagger (X:=X) (K:=k))) 1 := Bnd.diag zero_le_one (fun i => stagger_box i)
  have w := a.sq v
  refine (mass_pair _ _).trans ?_
  rw [show ∀ y : Vec (Basis X k), mass (-y) = mass y from fun y => by
    rw [← len_sq,len_neg,len_sq],mass_scale]
  linarith only [w,mode_bound false v,mode_bound true v,
    mass_pair (mode X false k *ᵥ v) (mode X true k *ᵥ v),cost_nonneg v]

end Osc
end HH
