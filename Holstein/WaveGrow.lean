module

public import Holstein.WaveFree
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {f g h : ℝ → ℝ}

def Bowl (k : ℝ) (f : ℝ → ℝ) :=
  ∀ x y, k * ((x-y)/2)^2 ≤ f x + f y - 2*f ((x+y)/2)

theorem bowl_floor {k : ℝ} (a : 0 < k) (h : Continuous f) (b : Bowl k f) :
    ∃ M : ℝ, ∀ x, k/4*x^2 - M ≤ f x := by
  have c : Continuous (fun x : ℝ => f x - k/2*x^2 - f 0) :=
    (h.sub (continuous_const.mul (continuous_id.pow 2))).sub continuous_const
  obtain ⟨w,t⟩ := (isCompact_Icc (a:=(-2:ℝ)) (b:=2)).bddBelow_image c.continuousOn
  let m := |w|
  have base (x : ℝ) (r : |x| ≤ 2) : f 0 - m + k/2*x^2 ≤ f x := by
    have p : w ≤ f x - k/2*x^2 - f 0 := t ⟨x,abs_le.mp r,rfl⟩
    dsimp [m];linarith [neg_le_abs w]
  have grow (n : ℕ) (x : ℝ) (l : 1 ≤ |x|) (r : |x| ≤ 2^n) :
      f 0 - m*|x| + k/2*x^2 ≤ f x := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero] at r
      have q := mul_le_mul_of_nonneg_left l (show 0 ≤ m from abs_nonneg _)
      linarith [base x (by linarith)]
    | succ n ih =>
      by_cases d : |x| ≤ 2
      · have q := mul_le_mul_of_nonneg_left l (show 0 ≤ m from abs_nonneg _)
        linarith [base x d]
      rw [pow_succ] at r
      have j := ih (x/2) (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith)
        (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith)
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at j
      have z := b x 0
      rw [add_zero,sub_zero] at z
      linarith
  refine ⟨m+m^2/k-f 0,fun x => ?_⟩
  by_cases d : |x| ≤ 2
  · linarith [base x d,div_nonneg (sq_nonneg m) a.le,mul_nonneg a.le (sq_nonneg x)]
  obtain ⟨n,r⟩ := pow_unbounded_of_one_lt |x| (by norm_num : (1:ℝ)<2)
  have j : m*|x| ≤ k/4*x^2 + m^2/k := by
    field_simp
    nlinarith [sq_nonneg (k*|x|-2*m),show (k*|x|)^2=k^2*x^2 by rw [mul_pow,sq_abs]]
  linarith only [j,grow n x (by linarith) r.le,show 0 ≤ m from abs_nonneg _]

end Wave
end HH
