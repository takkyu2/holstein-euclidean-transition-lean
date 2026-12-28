module

public import Holstein.DrumSector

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
open Wave
variable {Q : Glow.Field 2 L → ℝ} {H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ}

variable {ω : Fin 2 → ℤ} {d m₀ : ℝ}

def leakage (L : ℕ) [NeZero L] (ω : Fin 2 → ℤ) :=
  if ω = 0 then (0:ℝ≥0∞) else Rail.pos (-(4*‖Rail.wind L ω‖^2))

theorem leakage_sum (L : ℕ) [NeZero L] :
    ∑' ω : Fin 2 → ℤ, leakage L ω ≤ ENNReal.ofReal (1/100) := by
  have t := Rail.gaussian le_rfl (by decide) (0 : Glow.Field 2 L)
  simp only [zero_add] at t
  have a : Rail.pos (-48) * Rail.pos 7 ≤ ENNReal.ofReal (1/100) := by
    rw [← Rail.pos_add]
    apply ENNReal.ofReal_le_ofReal
    rw [show (-48:ℝ)+7 = -(20+21) by norm_num,exp_neg,exp_add,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num : (100:ℝ) ≤
      (20+1)*(21+1)) (mul_le_mul (add_one_le_exp _) (add_one_le_exp _) (by norm_num)
        (exp_pos _).le))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left t bot_le).trans a)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun ω => ?_
  unfold leakage
  split
  · exact bot_le
  next h =>
    rw [← Rail.pos_add]
    exact Rail.pos_mono (by linarith only [Rail.wind_gap le_rfl L h])

theorem leak_join (L : ℕ) [NeZero L] (f g : (Fin 2 → ℤ) → ℝ≥0∞) {A B : ℝ≥0∞}
    (h : f 0 + ENNReal.ofReal (1/100)*B ≤ A*g 0)
    (t : ∀ ω, ω ≠ 0 → f ω ≤ A*g ω + leakage L ω*B) :
    ∑' ω, f ω ≤ A*∑' ω, g ω := by
  have e : (∑' ω, if ω=0 then 0 else f ω) ≤
      A*(∑' ω, if ω=0 then 0 else g ω) + ENNReal.ofReal (1/100)*B := by
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_right (leakage_sum L) bot_le) _)
    rw [← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left,← tsum_add]
    refine tsum_le_tsum fun ω => ?_
    by_cases a : ω=0
    · rw [ite_eq_left a];exact bot_le
    rw [ite_eq_right a,ite_eq_right a];exact t ω a
  rw [Rail.isolate f,Rail.isolate g,mul_add]
  refine (add_le_add_right e (f 0)).trans ?_
  rw [add_comm (A * ∑' ω, if ω = 0 then 0 else g ω),← add_assoc]
  exact add_le_add_left h _

theorem budget (n : ℕ) {Z B M R : ℝ} (b : 0 ≤ B) (m : slack n ≤ M) (z : 0 ≤ Z)
    (t : 9/10*M-B ≤ R) (r : R ≤ 1) :
    ENNReal.ofReal (Z-Z*R) + ENNReal.ofReal (1/100)*ENNReal.ofReal (Z*(2*M+B)) ≤
      ENNReal.ofReal (1-slack n/2+2*B)*ENNReal.ofReal Z := by
  have d := (slack_pos n).trans_le m
  rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by nlinarith only [z,r])
    (by positivity),← ENNReal.ofReal_mul' z]
  apply ENNReal.ofReal_le_ofReal
  have e : 1-R+1/100*(2*M+B) ≤ 1-slack n/2+2*B := by linarith only [d,b,m,t]
  linarith only [mul_le_mul_of_nonneg_left e z]

theorem budget_tail (n : ℕ) {Z Y B M R E : ℝ} (b : 0 ≤ B) (m : slack n ≤ M)
    (z : 0 ≤ Z) (y : 0 ≤ Y) (e : 0 ≤ E) (g : Y ≤ E*Z)
    (t : -R ≤ E*Z*(11/10*M+B)) :
    ENNReal.ofReal (Y-R) ≤ ENNReal.ofReal (1-slack n/2+2*B)*ENNReal.ofReal Y +
      ENNReal.ofReal E * ENNReal.ofReal (Z*(2*M+B)) := by
  have d := (slack_pos n).trans_le m
  have a : 0 ≤ 1-slack n/2+2*B := by linarith only [slack_small n,b]
  rw [← ENNReal.ofReal_mul a,← ENNReal.ofReal_mul e,
    ← ENNReal.ofReal_add (mul_nonneg a y) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [t,mul_le_mul_of_nonneg_right m y,mul_le_mul_of_nonneg_right g d.le,
    mul_nonneg y d.le,mul_nonneg b y]

end Drum
end HH
