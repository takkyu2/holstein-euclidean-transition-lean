module

public import Holstein.TubeMob

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Fold

open Word Matrix

open Gas Wall Wall.Model Tri

variable {c : ℝ} {V : Type} {f : ℂ → Finset V → ℂ} {g : ℝ → Finset V → ℝ}

theorem margin_pos (hc : 1000000 ≤ c) : 0 < margin c :=
  mul_pos Net.dilute_pos (half_pos (allowed hc).1)

theorem margin_le (hc : 1000000 ≤ c) : margin c ≤ Net.dilute :=
  mul_le_of_le_one_right Net.dilute_pos.le (by linarith [(allowed hc).2])

theorem extra (hc : 1000000 ≤ c) {n : ℕ} (a : 0 < n) :
    2*(margin c)^n ≤ Net.dilute^n * tolerance c := by
  unfold margin
  rw [mul_pow,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg Net.dilute_pos.le _)
  have y := pow_le_pow_of_le_one (half_pos (allowed hc).1).le
    (show tolerance c/2 ≤ 1 by linarith [(allowed hc).2]) a
  linarith only [show (tolerance c/2)^n ≤ tolerance c/2 by simpa using y]

theorem mob_real {h : Finset V → ℝ} {k : Finset V → ℂ} (a : ∀ S, k S = h S) (C : Finset V) :
    mob k C = Complex.ofReal (mob h C) := by
  simp [mob,a]

theorem finite_field (hc : 1000000 ≤ c)
    (d : ∀ S, DifferentiableOn ℂ (fun z => f z S) (tube c))
    (a : ∀ u ∈ zone (32*c), ∀ S, f u S = g u S)
    (b : ∀ u ∈ zone (32*c), g u ∅ = 1)
    (h : ∀ z ∈ tube c, ∀ C, ‖mob (f z) C‖ ≤ margin c ^ C.card) :
    (∀ u ∈ zone (32*c), ∀ C, |mob (g u) C| ≤ Net.dilute ^ C.card) ∧
    (∀ u ∈ zone (32*c), ∀ v ∈ zone (32*c), ∀ C,
      |mob (g u) C-mob (g v) C| ≤ Net.dilute ^ C.card * (tolerance c * |u-v|)) := by
  constructor
  · intro u i C
    rw [← Real.norm_eq_abs,← Complex.norm_real,← mob_real (a u i)]
    exact (h _ (near_tube i) _).trans
      (pow_le_pow_left₀ (margin_pos hc).le (margin_le hc) _)
  intro u i v j C
  rcases C.eq_empty_or_nonempty with rfl|p
  · rw [mob_empty,mob_empty,b _ i,b _ j,sub_self,abs_zero]
    have := (allowed hc).1
    have := Net.dilute_pos
    positivity
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,← mob_real (a u i),
    ← mob_real (a v j),← mul_assoc]
  exact (steep (mob_diff d C) (fun z l => h z l C) i j).trans
    (mul_le_mul_of_nonneg_right (extra hc (card_pos.mpr p)) (abs_nonneg _))

end Fold
end HH
