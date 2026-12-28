module

public import Holstein.PrismMild

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Prism

variable {E : Type} {F : (E → ℝ) → ℝ} {A : (E → ℂ) → ℂ}
    {x y : E → ℝ} {M δ h t η p : ℝ} {n : ℕ}

def cutoff (M δ : ℝ) := (δ/(10000*M))^4

theorem cutoff_pos (m : 1 ≤ M) (u : 0 < δ) : 0 < cutoff M δ := by
  unfold cutoff;positivity

theorem base_le (m : 1 ≤ M) (u : δ ≤ 1) : δ/(10000*M) ≤ 1 :=
  (div_le_one (by positivity)).mpr (by linarith only [m,u])

theorem cutoff_le (m : 1 ≤ M) (t : 0 < δ) (u : δ ≤ 1) : cutoff M δ ≤ 1 :=
  pow_le_one₀ (by positivity) (base_le m u)

theorem Patch.raise (m : 1 ≤ M) (t : 0 < δ) (u : δ ≤ 1) (h : 1 ≤ n)
    (g : Patch (M^n) (cutoff M δ ^ n) A) : Mild (δ^n) (plug A) := by
  have p : 0 < δ/(10000*M) := by positivity
  rw [cutoff,← pow_mul,mul_comm 4,pow_mul] at g
  apply g.mild (one_le_pow₀ m) (pow_pos p _) (pow_le_one₀ p.le (base_le m u))
  have a : (10000:ℝ) ≤ 10000^n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10000) h
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ M^n)) (pow_pos p n).le).trans_eq ?_
  rw [← mul_pow,← mul_pow,mul_div_cancel₀ _ (by positivity)]

end Prism
end HH
