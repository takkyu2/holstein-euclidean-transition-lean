module

public import Holstein.KeelOutput

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {d N L b : ℕ} [NeZero L] [NeZero N]
    {j : d ≤ 3} {v p τ : ℝ} {S : Trial ρ₀}
    {a : Sites d L → Color} {D F : Glow.Field d L} {x y : Sites d L}
    {O : Glow.Field d L → ℝ≥0∞} {Q X : Finset (Sites d L)}
variable [NeZero S.m] (s : Scene j N L b τ p S v)
include s

theorem Scene.partition (a : Sites d L → Color) (u : Wick.Tiny D) :
    (∑ Q, segment j N τ p S v a Q 1 D) =
      ENNReal.ofReal (∑ t : Sites d L → Tri.Dial N, point S v D (dialAt a t)) := by
  have g : Fixed N (fun f => 1*truth S v a D f) := by
    simp only [one_mul];exact fixed S s.large a _ _ _
  have q := s.quadrature a u (O:=1) continuous_const (Rail.periodic_one d L)
    (fun _ => zero_le_one) (fun _ => ENNReal.ofReal_one.symm) g
  simp only [one_mul] at q
  unfold segment factor
  rw [← mul_sum,mul_assoc,mul_assoc,q,← ENNReal.ofReal_mul (coin_nn S v a N),mul_sum]
  rfl

theorem Scene.angle (a : Sites d L → Color) (r : Grove.reads x y F) :
    (∑ Q, segment j N τ p S v a Q (Wave.defect F) 0) =
      ENNReal.ofReal (∑ t : Sites d L → Tri.Dial N, defect x y (dialAt a t)*point S v 0 (dialAt a t)) := by
  have q := s.quadrature a Wick.tiny_zero (Wave.defect_cont F) (Rail.periodic_angle r)
    (h:=fun l => 1-cos (l x-l y)) (fun _ => sub_nonneg.mpr (cos_le_one _))
    (fun l => by rw [zero_add,Wave.defect,r l]) (cost S s.large a _ _ _ x y)
  unfold segment factor
  rw [← mul_sum,mul_assoc,mul_assoc,q,← ENNReal.ofReal_mul (coin_nn S v a N),mul_sum]
  refine congrArg ENNReal.ofReal (sum_congr rfl fun t _ => ?_)
  rw [defect,align,← cos_neg (Tri.arg _ - Tri.arg _),neg_sub,mul_left_comm]
  rfl

end Keel
end HH
