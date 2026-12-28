module

public import Holstein.PrismStrip

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Prism

variable {f : ℂ → ℂ} {x y a b M A R s t h η : ℝ} {z : ℂ}

theorem amplify {g : ℝ → ℂ} (a : ∀ x, ‖g x‖ ≤ A) (m : 0 ≤ M)
    (c : ∀ x h, ‖g (x+h+h) - g (x+h) - (g (x+h)-g x)‖ ≤ M*|h|^2)
    (e : 0 < η) (x h : ℝ) :
    ‖g (x+h)-g x‖ ≤ (2*A/η + 2*M*η)*|h| := by
  have y : 0 ≤ A := (norm_nonneg _).trans (a x)
  have s (t : ℝ) (p : η ≤ |t|) : ‖g (x+t)-g x‖ ≤ 2*A/η*|t| :=
    (norm_sub_le ..).trans ((add_le_add (a _) (a _)).trans
      ((show A+A = 2*A/η*η by rw [div_mul_cancel₀ _ e.ne',two_mul]).trans_le
        (mul_le_mul_of_nonneg_left p (by positivity))))
  have v (n : ℕ) (t : ℝ) (l : |t| ≤ 2*η) (r : η ≤ 2^n*|t|) :
      ‖g (x+t)-g x‖ ≤ (2*A/η+2*M*η)*|t|-M*|t|^2 := by
    induction n generalizing t with
    | zero =>
      rw [pow_zero,one_mul] at r
      linarith only [s t r,mul_le_mul_of_nonneg_left l (show 0 ≤ M*|t| by positivity)]
    | succ n ih =>
      by_cases k : η ≤ |t|
      · linarith only [s t k,mul_le_mul_of_nonneg_left l (show 0 ≤ M*|t| by positivity)]
      have j : |t+t| = 2*|t| := by rw [← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have b := ih (t+t) (by rw [j];linarith) (by rw [j,← mul_assoc,← pow_succ];exact r)
      rw [j,← add_assoc] at b
      have w := (norm_sub_le ..).trans (add_le_add b (c x t))
      rw [show g (x+t+t)-g x-(g (x+t+t)-g (x+t)-(g (x+t)-g x)) =
        (g (x+t)-g x)+(g (x+t)-g x) by abel,← two_smul ℝ,norm_smul,Real.norm_of_nonneg
        (by norm_num : (0:ℝ) ≤ 2)] at w
      linarith only [w,mul_nonneg m (sq_nonneg |t|)]
  by_cases p : η ≤ |h|
  · exact (s _ p).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (abs_nonneg _))
  by_cases q : h = 0
  · simp [q]
  obtain ⟨n,r⟩ := pow_unbounded_of_one_lt (η/|h|) (by norm_num : (1:ℝ) < 2)
  exact (v n h (by linarith) ((div_lt_iff₀ (abs_pos.mpr q)).mp r).le).trans
    (sub_le_self _ (by positivity))

end Prism
end HH
