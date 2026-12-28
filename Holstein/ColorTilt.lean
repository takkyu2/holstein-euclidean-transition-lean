module

public import Holstein.CenterZ

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


def tunedField (X : Type) [Fintype X] (c k q ℓ : ℝ) := k + ℓ / (c * size X * q)
def tiltZ (q ℓ : ℝ) (p : Point) := exp (ℓ * zsum p / q)
def shifted (q ℓ : ℝ) (g : Point → ℝ) (p : Point) := tiltZ q ℓ p * g p

theorem tilt_cont (q ℓ : ℝ) : Continuous (tiltZ q ℓ) := by
  unfold tiltZ zsum
  fun_prop

variable {X : Type} [Fintype X] [DecidableEq X]


theorem tilt_weight [Nonempty X] {c : ℝ} (hc : 0 < c) (k q ℓ : ℝ) (i : Double X) :
    raw c (tunedField X c k q ℓ) i = tiltZ q ℓ (point i) * raw c k i := by
  rw [raw_shift c k,tiltZ]
  congr 2
  simp only [point,zsum,bloch,num,tunedField,add_sub_cancel_left]
  by_cases g : q=0
  · simp [g]
  have := size_pos X
  field_simp

theorem tilted_sum (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    {c : ℝ} (hc : 0 < c) (k q ℓ : ℝ) (g : Point → ℝ) :
    observe X c k (shifted q ℓ g) =
      (∑ i : Double X, raw c (tunedField X c k q ℓ) i * g (point i)) /
      part (pulled X k) (spinBeta X c) := by
  rw [observe,onGrid,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sample_ratio,as_part,tilt_weight hc k,shifted];ring

theorem tilted_part (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    {c : ℝ} (hc : 0 < c) (k q ℓ : ℝ) :
    observe X c k (tiltZ q ℓ) = part (pulled X (tunedField X c k q ℓ)) (spinBeta X c) /
      part (pulled X k) (spinBeta X c) := by
  have a : shifted q ℓ (fun _ => 1) = tiltZ q ℓ := funext (fun p => mul_one _)
  simpa only [a,mul_one,as_part] using tilted_sum X hc k q ℓ (fun _ => 1)

theorem tilted_average (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    {c : ℝ} (hc : 0 < c) (k q ℓ : ℝ) (g : Point → ℝ) :
    observe X c (tunedField X c k q ℓ) g =
      observe X c k (shifted q ℓ g) / observe X c k (tiltZ q ℓ) := by
  rw [tilted_sum X hc,tilted_part X hc,div_div_div_cancel_right₀ (part_pos ..).ne',
    observe,onGrid,Finset.sum_div]
  exact sum_congr rfl fun i _ => by rw [sample_ratio,as_part,div_mul_eq_mul_div]

variable {c H x y r : ℝ} {s : Cell.Spin} {h : ℕ → ℝ}

theorem Meeting.jump_pos (e : Meeting c H x y s) : 0 < jump x y s :=
  (by norm_num : (0:ℝ) < 8/5).trans_le e.q_bound.1

theorem tilt_plane (e : Meeting c H x y s) (ℓ : ℝ) :
    tiltZ (jump x y s) ℓ (plane s) =
      exp (ℓ * (x+y) / jump x y s) * exp ℓ := by
  rw [tiltZ,← exp_add]
  have g := e.jump_pos
  congr 1
  rw [zsum,plane]
  field_simp
  unfold jump zc
  ring

theorem shift_target (e : Meeting c H x y s) (r ℓ : ℝ) (g : Point → ℝ) :
    target x y s r (shifted (jump x y s) ℓ g) =
    exp (ℓ * (x+y) / jump x y s) *
      (g (poleP x y) * Pweight r + g (poleM x y) * Pweight r +
        exp ℓ * g (plane s) * Sweight r) := by
  have a : tiltZ (jump x y s) ℓ (poleP x y) = exp (ℓ * (x+y) / jump x y s) := rfl
  have b : tiltZ (jump x y s) ℓ (poleM x y) = exp (ℓ * (x+y) / jump x y s) := by
    rw [add_comm x y];rfl
  rw [target,shifted,shifted,shifted,a,b,tilt_plane e]
  ring

end Macro
end HH
