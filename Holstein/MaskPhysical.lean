module

public import Holstein.MaskProduct
public import Holstein.TiltChoice

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d N L : ℕ} [NeZero N] [NeZero L]

open Wall Wall.Model Tri

omit [NeZero N] [NeZero L] in
theorem common_mean (w : ℝ) (q : Wall.Dist (Config d N L)) (i j : Sites d L) :
    w^2 * (1 - 2*q.prob (fun z => (z i).1 = .sc ∨ (z i).1 ≠ (z j).1)) ≤
      q.avg (fun z => commonValue w i j (fun l => (z l).1)) := by
  rw [Wall.Dist.prob,← q.scale,← q.const (1:ℝ),← q.sub,← q.scale]
  refine q.le fun z _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  by_cases e : i=j
  · subst j
    cases y : (z i).1 <;> norm_num [y,q.const,ink]
  rw [ite_eq_right e]
  cases a : (z i).1 <;> cases b : (z j).1 <;> norm_num [a,b,q.const,ink]


theorem lower_charge (R : Run) [NeZero R.m] (s : 2*R.m < N)
    (r : R.D.r = Ratio d R.D.c R.D.x R.D.y R.D.s) (h : 3 ≤ L) (ht : 0 < R.t)
    {b : d ≤ 3} {f : Gas.Activities d N L} (a : Gas.Diagram R.D.c b (Gas.activities f))
    (i : Realized R f) (v : ℝ) (p : v ∈ zone (32*R.D.c))
    {u : ℝ} (g : u ∈ zone (32*R.D.c)) (e : v < u) (m : 2 ≤ d) (hc : 1000000 ≤ R.D.c)
    (z : Favor R.D.meet (Gas.remainder b (Gas.activities f)) u v) (x y : Sites d L) :
    6/25 ≤ Z8.charged R.m R.t R.time (Z8.field R.m R.t (atU R v)) x y R.K := by
  refine le_trans ?_ (Z8.sample_comparison d R.m L R.K _ _ _ (lowers R.D.meet.gap x y))
  rw [← color_average R s r h ht a i v p]
  refine le_trans ?_ (common_mean _ _ _ _)
  have q := R.D.meet.gap
  have t : (3/4:ℝ)^2 ≤ wc R.D.x R.D.y ^ 2 := by gcongr
  refine le_trans (b:=(3/4:ℝ)^2 * (1 - 2*(7*(1/5000)))) (by norm_num) ?_
  exact mul_le_mul t (by linarith only [charge_side R.D.meet m b hc a.small g p z e x y,(allowed hc).2]) (by norm_num) (sq_nonneg _)

end Period
end HH
