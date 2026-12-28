module

public import Holstein.OscRelative

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Osc

open Heat Flow Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}

theorem polar_bound {I : Type} [Fintype I] (a b q : Vec I)
    (h : q ⬝ᵥ b = q ⬝ᵥ a) :
    2*mass q - 8*mass a ≤ mass (a+b-(2:ℝ) • q) := by
  have l : mass (a+b-(2:ℝ) • q) = mass (a+b) - 8*(q ⬝ᵥ a) + 4*mass q := by
    rw [mass_dot,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (a+b) ((2:ℝ) • q)]
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,← mass_dot,dotProduct_add q,h]
    ring
  have j := mass_nonneg (q-(2:ℝ) • a)
  rw [mass_dot,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm q ((2:ℝ) • a)] at j
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,← mass_dot,dotProduct_comm a q] at j
  linarith only [l,j,mass_nonneg (a+b)]

omit [Nonempty X] in
theorem polar (v : Vec (Basis X K)) :
    (diagonal stagger *ᵥ v) ⬝ᵥ (mode X true K *ᵥ v) =
      (diagonal stagger *ᵥ v) ⬝ᵥ (mode X false K *ᵥ v) := by
  rw [← mode_T,dotProduct_mulVec,vecMul_transpose,mulVec_mulVec,← commutes]
  rw [← mulVec_mulVec,dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,diagonal_transpose]

theorem raw_lower (v : Vec (Basis X K)) :
    2 * mean v (fun s => stagger s ^2) - (8/vol X)*cost v ≤
      mass (coordinate X K *ᵥ v) := by
  have h := mode_mass false v
  simp only [Bool.false_eq_true,↓reduceIte,mul_zero,zero_mul,add_zero] at h
  have g : 8*mass (mode X false K *ᵥ v) ≤ 8/vol X*cost v := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (vol_pos _)]
    linarith only [h]
  have e : mass (diagonal stagger *ᵥ v) = mean v (fun s => stagger s ^2) := by
    simp only [mass,mean,mulVec_diagonal,mul_pow]
  rw [coordinate,sub_mulVec,add_mulVec,smul_mulVec,← e]
  exact (sub_le_sub le_rfl g).trans (polar_bound _ _ _ (polar v))

end Osc
end HH
