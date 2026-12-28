module

public import Holstein.DrumPitch

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Period Z8 Glow Globe
variable {L r R n m : ℕ} [NeZero L] {a x y z v w : Sites 2 L} {i : Fin 2}
    {A B : Finset (Roads 2 L)} {F G D : Glow.Field 2 L} {f g : Sites 2 L → ℝ}
    {l j o : List (Sites 2 L)} {X Y : Finset (Sites 2 L)}
    {U V : Glow.Field 2 L → ℝ} {h : Glow.Field 2 L → ℂ} {k t s : ℝ}
open Grove
variable {p : List (Token 2 L)} {b : ℕ} {α γ : Token 2 L} {S : Finset (Finset (Roads 2 L))}

open Spread Wave

theorem anchor_span (x y : Sites 2 L) (n : ℕ) :
    sep (anchor n x) (anchor n y) = sep x y := by
  simp only [anchor,sep,Loop.lower,sub_sub_sub_cancel_right]

theorem adjust_cost (n : ℕ) (c : outer (n+1) ≤ L) (x : Sites 2 L) (u : Shifts L (n+1)) :
    Move x L (readAt n (x+u.val)) (readAt (n+1) x) 2200 := by
  let z := anchor n (x+u.val)
  have p : sep z (anchor (n+1) x) ≤ 17 * outer (n+1) := by
    have a := anchor_near (x+u.val) n
    have b := moved x u
    have d := anchor_near x (n+1)
    rw [Loop.reverse] at d
    have t := Loop.triangle (x+u.val) x (anchor (n+1) x)
    have g := outer_gap n
    exact (Loop.triangle _ (x+u.val) _).trans (by unfold z;omega)
  rw [outer_step] at c
  have i := inflate (outer_one _) c z
  rw [← outer_step] at i
  exact ((i.expand (y:=x) (R:=L) (fun w _ => sep_bound w x) le_rfl).trans
    (whole_move (outer_one _) p x)).pad le_rfl (by norm_num)

theorem shift_cost (n : ℕ) (c : outer (n+1) ≤ L) (x y : Sites 2 L) (u : Shifts L (n+1)) :
    ‖pitch n (x+u.val) (y+u.val) - pitch (n+1) x y‖ ≤ 4400 := by
  refine projected_norm ((flat univ).sub_mem (pitch_mem ..) (pitch_mem ..)) (fun v => ?_)
    (by norm_num)
  rw [inner_sub_left,pitch_eval,pitch_eval]
  have a := abs_le.mp (route_pay (adjust_cost n c x u) v)
  have b := abs_le.mp (route_pay (adjust_cost n c y u) v)
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

def reachRatio : ℕ := 4^150
def spanRatio : ℕ := reachRatio*2^1024
def feeMax : ℝ := 4400 + 8*(spanRatio:ℝ)
def cold (k : ℝ) := feeMax^2 ≤ k/10000000

theorem cold.shift (s : cold k) (c : outer (n+1) ≤ L) (x y : Sites 2 L)
    (u : Shifts L (n+1)) :
    ‖pitch n (x+u.val) (y+u.val) - pitch (n+1) x y‖^2 ≤ k/10000000 :=
  le_trans (pow_le_pow_left₀ (norm_nonneg _) (le_trans (shift_cost n c x y u)
    (by unfold feeMax;linarith [Nat.cast_nonneg (α:=ℝ) spanRatio])) 2) s

theorem cold.last (s : cold k) (h : sep x y < reachRatio * outer (n+1)) :
    ‖pitch n x y‖^2 ≤ k/10000000 := by
  have a : sep (anchor n x) (anchor n y) ≤ spanRatio * outer n := by
    rw [anchor_span,spanRatio,mul_assoc,← outer_step];exact h.le
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (b:=feeMax) ?_ 2) s
  refine projected_norm (pitch_mem ..) (fun u => ?_) (by unfold feeMax;positivity)
  rw [pitch_eval]
  exact (route_pay (whole_move (outer_one _) a x) u).trans
    (mul_le_mul_of_nonneg_right (by unfold feeMax;linarith) (norm_nonneg _))

end Drum
end HH
