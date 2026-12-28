module

public import Holstein.PolarPulse

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Period
variable {d L k : ℕ} [NeZero L]

def frequency (L k : ℕ) := (k:ℝ) * (2 * π) / L

def cosine (L k : ℕ) (b : Fin d) (x : Sites d L) := cos (frequency L k * (x b).val)

def polarization (a i : Fin d) := if i = a then (1:ℝ) else 0

def transverseWave (L k : ℕ) (a b : Fin d) := Ward.polar (polarization a) (cosine L k b)

omit [NeZero L] in
theorem frequency_nn (L k : ℕ) : 0 ≤ frequency L k := by unfold frequency; positivity

theorem frequency_period (k : ℕ) : frequency L k * L = (k:ℝ)*(2*π) := by
  rw [frequency,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne L))]

theorem cosine_shift (k : ℕ) (x y : Fin L) (r : ℝ) :
    cos (frequency L k * (x+y).val + r) =
      cos (frequency L k * x.val + frequency L k * y.val + r) := by
  rw [Fin.val_add_eq_ite]
  split
  · rename_i h
    rw [Nat.cast_sub h,Nat.cast_add,mul_sub,mul_add,frequency_period,sub_add_eq_add_sub,
      cos_sub_nat_mul_two_pi]
  rw [Nat.cast_add,mul_add]

theorem cosine_profile (k : ℕ) (b : Fin d) : Ward.Profile (cosine L k b) (frequency L k) := by
  refine ⟨frequency_nn ..,fun _ => abs_cos_le_one _,fun x y => ?_⟩
  let z := x b-y b
  let p := frequency L k
  have hp : 0 ≤ p := frequency_nn ..
  have h : cosine L k b x = cos (p * z.val + p * (y b).val) := by
    simpa [z,p,cosine] using cosine_shift k (x b-y b) (y b) 0
  have t : wrap z ≤ sep x y := Finset.le_sup (f:=fun i => wrap (x i-y i)) (mem_univ b)
  refine le_trans (b:=p * (wrap z:ℝ)) ?_
    (mul_le_mul_of_nonneg_left (by exact_mod_cast t) hp)
  rw [h]
  change |cos (p * (y b).val) - _| ≤ _
  unfold wrap
  rcases le_total z.val (L-z.val) with u|u
  · rw [min_eq_left u]
    refine le_trans (abs_cos_sub_cos_le ..) ?_
    rw [show p * (y b).val - (p*z.val+p*(y b).val) = -(p*z.val) by ring,
      abs_neg,abs_of_nonneg (by positivity)]
  rw [min_eq_right u,Nat.cast_sub z.isLt.le,
    ← cos_sub_nat_mul_two_pi (p*z.val + p*(y b).val) k,← frequency_period (L:=L)]
  refine le_trans (abs_cos_sub_cos_le ..) ?_
  have s : 0 ≤ (L:ℝ) - z.val := sub_nonneg.mpr (by exact_mod_cast z.isLt.le)
  change |p * (y b).val - (p*z.val+p*(y b).val-p*L)| ≤ _
  rw [show p * (y b).val - (p*z.val+p*(y b).val-p*L) = p*(L-z.val:ℝ) by ring,
    abs_of_nonneg (mul_nonneg hp s)]

end Z8
end HH
