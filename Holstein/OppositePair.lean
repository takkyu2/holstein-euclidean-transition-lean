module

public import Holstein.HarmonicAverage
public import Holstein.OppositeDecay

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d N L : ℕ} [NeZero N] [NeZero L]

open Tri Wall Wall.Model

theorem pair_decay (R : Run) [NeZero R.m] (s : 2*(R.m+1) < N)
    (r : R.D.r = Ratio d R.D.c R.D.x R.D.y R.D.s) (h : 3 ≤ L) (ht : 0 < R.t)
    {b : d ≤ 3} {f : Gas.Activities d N L} (a : Rich R.D.c b (Gas.activities f))
    (i : Realized R f) {u v : ℝ} (g : u ∈ zone (32*R.D.c)) (t : v ∈ zone (32*R.D.c))
    (p : v < u) (l : 1 ≤ (L:ℝ)*|v-u|) (m : 2 ≤ d) (c : 1000000 ≤ R.D.c)
    (z : Favor R.D.meet (Gas.remainder b (Gas.activities f)) u v)
    {F : Z8.Box d L → ℝ} (q : Slow d L F) {x y : Sites d L} (e : x ≠ y) :
    |Z8.paired R.m R.t R.time (Z8.field R.m R.t (atU R v)) x y R.K| ≤
      (quantum R.D.s.2)^2 * fading L (F x-F y) := by
  rw [bare_average R s r h ht a.toDiagram i v t e,abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine odd_small R.D.meet m c a g t z l q x y (fun i j => cos (Tri.gap j i))
    (fun _ _ => abs_cos_le_one _) ?_
  intro j k
  rw [mirror,ite_eq_right (not_lt.mpr (sub_nonpos.mpr p.le))]
  exact half_angle k j

end Period
end HH
