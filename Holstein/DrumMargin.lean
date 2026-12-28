module

public import Holstein.DrumStation
public import Holstein.SpanDistance
public import Holstein.SheetWalk

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge HH.Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {N L b : ℕ} [NeZero L] [NeZero N]
    {j : 2 ≤ 3} {v p τ : ℝ} {S : Trial ρ₀}
    {a : Sites 2 L → Color} {D F : Glow.Field 2 L} {x y : Sites 2 L}
    {O : Glow.Field 2 L → ℝ≥0∞} {Q X : Finset (Sites 2 L)}
variable [NeZero S.m]
variable {P : Wall.Dist (Tri.Config 2 N L)}
open scoped Classical
open Keel

open Z8

def SparsePath (o : Option Bool) (P : Wall.Dist (Tri.Config 2 N L)) :=
  ∀ x y, cost o P x y ≤ 3 * exp (-(sep x y:ℝ)/4)

theorem fast (r : ℕ) (h : 10000 ≤ r) : 3 * exp (-(r:ℝ)/4) ≤ depth r / 40 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (depth_big r) (by norm_num))
  have a : (10000:ℝ) ≤ r := by exact_mod_cast h
  have b := pow_le_pow_left₀ (show 0 ≤ (r:ℝ)/8+1 by positivity) (add_one_le_exp _) 2
  rw [sq,sq,← exp_add,show (r:ℝ)/8+r/8 = r/4 by ring] at b
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_div,div_le_div_iff₀ (exp_pos _) (by positivity)]
  nlinarith only [b,a,mul_nonneg (sub_nonneg.mpr a) (Nat.cast_nonneg (α:=ℝ) r)]

theorem margin (r : ℕ) :
    allowance2 r + charge r * ENNReal.ofReal (1/100) + 2 * ENNReal.ofReal (depth r/40) ≤
      ENNReal.ofReal (1-depth r/8) := by
  have i := depth_pos r
  have a : 0 ≤ 1-depth r/4 := by linarith only [depth_small r]
  rw [allowance2,charge,← ENNReal.ofReal_mul i.le,← ENNReal.ofReal_add a (by positivity),
    ← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (add_nonneg a (by positivity)) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [i])

theorem divide {q : ℝ} {Z : ℝ≥0∞} (r : ℕ) (h : Z ≠ 0) (l : Z ≠ ⊤)
    (w : volume2 L * (ENNReal.ofReal (1-q) * Z) ≤
      volume2 L * (allowance2 r * Z + charge r * (ENNReal.ofReal (1/100) * Z)) +
      volume2 L * (2 * (ENNReal.ofReal (depth r/40) * Z))) : depth r/8 ≤ q := by
  have d : volume2 L ≠ 0 := by
    unfold volume2
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have z : volume2 L ≠ ⊤ := by simp [volume2]
  rw [← mul_add,ENNReal.mul_le_mul_iff_right d z,← mul_assoc,← add_mul,← mul_assoc,← add_mul,
    ENNReal.mul_le_mul_iff_left h l] at w
  have p := (ENNReal.ofReal_le_ofReal_iff (by linarith only [depth_small r] :
    0 ≤ 1-depth r/8)).mp (w.trans (margin r))
  linarith only [p]

variable (h : Keel.Rich j N L b τ p S v P)
    (e : cold (Arc.strength τ)) (s : SparsePath ρ₀ P)
include h e s

theorem signal_bound (x y : Sites 2 L) (g : 10000 ≤ sep x y) :
    depth (sep x y)/8 ≤ P.avg (align x y) := by
  let Z := Keel.total (L:=L) j N τ p S v 1 0
  have t : Z = ENNReal.ofReal (Period.Z S 2 L v) := h.volume h.weight_eq
  apply divide (L:=L) (Z:=Z) _ (by rw [t]; exact (ENNReal.ofReal_pos.mpr
    (Macro.part_pos _ _)).ne') (by rw [t];exact ENNReal.ofReal_ne_top)
  have w := accrue h.toScene e x y
  simp only [response h,sum_const,card_univ,nsmul_eq_mul] at w
  refine w.trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (h.bound x) bot_le) _) bot_le) ?_)
  rw [volume2,← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [fee_eq h.toScene h.weight_eq]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal ?_) bot_le) bot_le
  refine (s (x+i) (y+i)).trans ?_
  rw [parallel]
  exact fast _ g

theorem bare_bound (i : 0 < S.t) (x y : Sites 2 L) (g : 10000 ≤ sep x y) :
    (exp (-2)/6)^2 * (depth (sep x y)/8) ≤
      Z8.paired S.m S.t S.time (Z8.field S.m S.t (atU S v)) x y S.K := by
  have d : x ≠ y := by rintro rfl;rw [sep_self] at g;omega
  rw [h.bare i d]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (base_amp _) 2)
    (signal_bound h e s x y g) (by have := depth_pos (sep x y);positivity) (sq_nonneg _)

end Drum
end HH
