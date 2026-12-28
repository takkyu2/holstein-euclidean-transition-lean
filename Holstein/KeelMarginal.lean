module

public import Holstein.CanopyRare
public import Holstein.CanopyFace
public import Holstein.KeelMarks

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
variable {P : Wall.Dist (Tri.Config d N L)}
open scoped Classical

def paint (t : Tri.Config d N L) : Sites d L → Color := fun i => (t i).1

def Marginal (S : Trial ρ₀) [NeZero S.m] (v : ℝ) (P : Wall.Dist (Tri.Config d N L)) :=
  ∀ t, point S v 0 t = Period.Z S d L v * P.w t

include s

theorem Scene.event (e : (Sites d L → Color) → Prop) [DecidablePred e] :
    (∑ i : Sample d L with e i.1, mass j N τ p S v i) =
      ENNReal.ofReal (∑ t : Tri.Config d N L with e (paint t), point S v 0 t) := by
  rw [sum_filter,sum_filter,Fintype.sum_prod_type,← Equiv.sum_comp (peel (Sites d L) N),
    Fintype.sum_prod_type,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sum_nonneg fun _ _ => by
      split;exact s.nn ..;exact le_rfl)]
  refine sum_congr rfl fun a _ => ?_
  change (∑ Q, if e a then segment j N τ p S v a Q 1 0 else 0) =
    ENNReal.ofReal (∑ i : Sites d L → Tri.Dial N, if e a then point S v 0 (dialAt a i) else 0)
  by_cases w : e a
  · simpa only [w,ite_true] using s.partition a Wick.tiny_zero
  simp [w]

theorem Scene.volume (m : Marginal S v P) :
    (∑ i : Sample d L, mass j N τ p S v i) = ENNReal.ofReal (Period.Z S d L v) := by
  change total j N τ p S v 1 (0 : Glow.Field d L) = _
  rw [s.twist Wick.tiny_zero]
  unfold Marginal at m
  simp_rw [m]
  rw [← mul_sum,P.total,mul_one]

theorem Scene.prob (m : Marginal S v P) (e : (Sites d L → Color) → Prop) [DecidablePred e] :
    (∑ i : Sample d L with e i.1, mass j N τ p S v i) =
      ENNReal.ofReal (P.prob fun t => e (paint t)) * ∑ i : Sample d L, mass j N τ p S v i := by
  rw [s.event e,s.volume m,mul_comm,← ENNReal.ofReal_mul (show 0 ≤ Period.Z S d L v from (Macro.part_pos _ _).le),
    P.prob_formula,sum_filter,mul_sum]
  refine congrArg ENNReal.ofReal (sum_congr rfl fun t _ => ?_)
  by_cases h : e (paint t) <;> simp [h,m t]

end Keel
end HH
