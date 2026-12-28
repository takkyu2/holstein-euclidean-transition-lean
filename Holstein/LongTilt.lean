module

public import Holstein.FilterColor

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X]


variable {c H x y r : ℝ} {s : Cell.Spin} {h z : ℕ → ℝ}

theorem tilt_penalty (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (hc : 0 < c) (k x y : ℝ) (s : Cell.Spin) (a : Bool) {v : ℝ} (hv : 0 ≤ v) :
    observe X c k (good x y s a) *
      observe X c (tunedField X c k (jump x y s) (turn a v)) (bad x y s a) ≤
        exp (-(v/4)) := by
  let G := observe X c k (good x y s a)
  let D := observe X c k (tiltZ (jump x y s) (turn a v))
  let B := observe X c k (shifted (jump x y s) (turn a v) (bad x y s a))
  let V := exp (v*(origin x y s a + 3/4))
  have z : 0 < D := by
    rw [show D = _ from tilted_part X hc k (jump x y s) (turn a v)]
    exact div_pos (part_pos ..) (part_pos ..)
  have g : 0 ≤ G := sum_nonneg fun _ _ =>
    mul_nonneg (sample_nn ..) (ramp_bounds _).1
  have j : V * G ≤ D := by
    rw [show V * G = observe X c k (fun p => V * good x y s a p) from
      (observe_scale ..).symm]
    exact grid_mono fun _ => good_under x y s a hv _
  have b : B ≤ exp (-(v/4)) * V := by
    rw [show exp (-(v/4)) * V = exp (v*(origin x y s a + 1/2)) by
      unfold V; rw [← exp_add];congr 1;ring,
      ← observe_const X c k (exp _)]
    exact grid_mono fun _ => bad_over x y s a hv _
  rw [tilted_average X hc]
  change G * (B / D) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ z]
  calc
    _ ≤ G * (exp (-(v/4)) * V) := mul_le_mul_of_nonneg_left b g
    _ = exp (-(v/4)) * (V * G) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left j (exp_pos _).le

def far (h z : ℕ → ℝ) (c x y : ℝ) (s : Cell.Spin) (a : Bool) (n : ℕ) :=
  tunedField (Fin n) c (h n) (jump x y s) (turn a (z n))

theorem exclude_other (e : Meeting c H x y s) (q : Center c H r h) (hr : 0 < r)
    (a : Bool) (t : Tendsto z atTop atTop) :
    Tendsto (fun n => observe (Fin n) c (far h z c x y s a n) (bad x y s a)) atTop (𝓝 0) := by
  have m : 0 < target x y s r (good x y s a) := by
    obtain ⟨p,g,j,_⟩ := colors_at e a
    rw [target,p,g,j]
    cases a <;> simp only [Bool.false_eq_true,↓reduceIte,zero_mul,one_mul,zero_add,add_zero,
      Pweight,Sweight] <;> positivity
  have k := colors_limit e q (good_cont x y s a)
  have u := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (t.atTop_div_const (by norm_num : (0:ℝ)<4)))).div k m.ne'
  rw [zero_div] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
  · exact Eventually.of_forall fun _ => sum_nonneg fun _ _ =>
      mul_nonneg (sample_nn ..) (ramp_bounds _).1
  filter_upwards [eventually_gt_atTop 0,k.eventually (lt_mem_nhds m),
    t.eventually (eventually_ge_atTop 0)] with n hn j v
  let : NeZero n := ⟨hn.ne'⟩
  rw [Pi.div_apply,le_div_iff₀ (show 0 < observe (Fin n) c (h n) (good x y s a) from j),mul_comm]
  exact tilt_penalty _ e.cpos _ _ _ _ _ v

end Macro
end HH
