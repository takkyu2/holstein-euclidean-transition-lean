module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp

/-!
Exact radial inversion for the finite-c two-disk variational problem.
The derivative estimates do not use an expansion at infinite c.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace HH
namespace Cell

variable {x y : ℝ}

theorem increasing {f : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hd : ∀ t ∈ D, ∃ z > 0, HasDerivAt f z t) : StrictMonoOn f D := by
  refine strictMonoOn_of_deriv_pos hD (fun t ht => ?_) (fun t ht => ?_)
  · obtain ⟨_,_,h⟩ := hd t ht
    exact h.continuousAt.continuousWithinAt
  obtain ⟨z,hz,h⟩ := hd t (interior_subset ht)
  rwa [h.deriv]

theorem dhyp (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have hp := (cosh_pos x).ne'
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) hp
  change HasDerivAt (fun u => sinh u / cosh u) _ x at h
  simp only [tanh_eq_sinh_div_cosh]
  convert h using 1
  · ext z; exact tanh_eq_sinh_div_cosh z
  field_simp

theorem hyp_slope (x : ℝ) : 0 < 1 - tanh x ^ 2 := by
  nlinarith [neg_one_lt_tanh x,tanh_lt_one x]

theorem hyp_mono : StrictMono tanh :=
  strictMonoOn_univ.mp (increasing convex_univ fun x _ => ⟨_,hyp_slope x,dhyp x⟩)

theorem hyp_pos (hx : 0 < x) : 0 < tanh x := by
  simpa only [tanh_zero] using hyp_mono hx

theorem hyp_lower (x : ℝ) : 1 - 2 * exp (-(2*x)) ≤ tanh x := by
  rw [tanh_eq, le_div_iff₀ (by positivity),two_mul x,neg_add,exp_add]
  have hp := exp_pos (-x)
  nlinarith [show exp (-x) * exp (-x) * exp x = exp (-x) by
    rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one],
    show 0 < exp (-x) * exp (-x) * exp (-x) by positivity]

def scale (x : ℝ) := x / tanh x
def slopeY (x : ℝ) := (tanh x - x * (1 - tanh x ^ 2)) / tanh x ^ 2
def accelY (x : ℝ) := 2 * (1 - tanh x ^ 2) * (x - tanh x) / tanh x ^ 3
def thirdY (x : ℝ) :=
  2 * (1 - tanh x ^ 2) * ((tanh x ^ 2 - 3) * x + 3 * tanh x) / tanh x ^ 4

theorem dscale (hx : 0 < x) : HasDerivAt scale (slopeY x) x := by
  have h := (hasDerivAt_id' x).div (dhyp x) (hyp_pos hx).ne'
  rw [one_mul] at h
  exact h

theorem dslopeY (hx : 0 < x) : HasDerivAt slopeY (accelY x) x := by
  have hr := (hyp_pos hx).ne'
  have h := dhyp x
  have p := h.pow 2
  have d := (h.sub ((hasDerivAt_id' x).mul (p.const_sub 1))).div p (pow_ne_zero 2 hr)
  convert d using 1 <;> try rfl
  simp only [accelY, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

theorem daccelY (hx : 0 < x) : HasDerivAt accelY (thirdY x) x := by
  have hr := (hyp_pos hx).ne'
  have h := dhyp x
  have d := ((((h.pow 2).const_sub 1).const_mul 2).mul
    ((hasDerivAt_id' x).sub h)).div (h.pow 3) (pow_ne_zero 3 hr)
  convert d using 1 <;> try rfl
  simp only [thirdY, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

theorem slopeY_pos (hx : 0 < x) : 0 < slopeY x := by
  have hs := self_lt_sinh_iff.mpr hx
  have hc := one_le_cosh x
  have u : x < sinh x * cosh x := by nlinarith
  have hp := cosh_pos x
  refine div_pos ?_ (pow_pos (hyp_pos hx) 2)
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  nlinarith [congrArg (fun z => x * z) (cosh_sq_sub_sinh_sq x)]

theorem scale_inc : StrictMonoOn scale (Ioi 0) :=
  increasing (convex_Ioi _) fun _ h => ⟨_,slopeY_pos h,dscale h⟩

theorem scale_third (hx : 3 ≤ x) : x * thirdY x + 3 * accelY x < 0 := by
  have h := hyp_pos (by linarith : 0 < x)
  have t := tanh_lt_one x
  have p : (tanh x ^ 2 - 3) * x ^ 2 + 6 * tanh x * x - 3 * tanh x ^ 2 < 0 := by
    nlinarith [mul_neg_of_neg_of_pos (by linarith [hyp_slope x] : tanh x ^ 2 - 1 < 0)
      (by positivity : 0 < x ^ 2), mul_pos (by linarith : 0 < x - 3 * tanh x)
      (by linarith : 0 < x)]
  rw [show x * thirdY x + 3 * accelY x = 2 * (1 - tanh x ^ 2) *
      ((tanh x ^ 2 - 3) * x ^ 2 + 6 * tanh x * x - 3 * tanh x ^ 2) / tanh x ^ 4 by
    unfold thirdY accelY
    field_simp
    ring]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [hyp_slope x]) p)
    (by positivity)

end Cell
end HH
