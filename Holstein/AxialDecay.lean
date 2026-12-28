module

public import Holstein.MaskPhysical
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

theorem color_moment (R : Run) [NeZero R.m] (s : 2*R.m < N)
    (r : R.D.r = Ratio d R.D.c R.D.x R.D.y R.D.s) (h : 3 ≤ L) (ht : 0 < R.t)
    {b : d ≤ 3} {f : Gas.Activities d N L} (a : Gas.Diagram R.D.c b (Gas.activities f))
    (i : Realized R f) (v : ℝ) (p : v ∈ zone (32*R.D.c)) {x y : Sites d L} (e : x ≠ y) :
    Z8.charged R.m R.t R.time (Z8.field R.m R.t (atU R v)) x y R.K =
      wc R.D.x R.D.y ^ 2 * (law R.D.meet (Gas.remainder b (Gas.activities f)) v).avg
        (fun z => ink (z x).1 * ink (z y).1) := by
  rw [← Dist.scale,color_average R s r h ht a i v p
    (fun c => wc R.D.x R.D.y ^ 2 * (ink (c x) * ink (c y)))]
  exact congrArg (Z8.sampleAt _ _ _ _ _ _ _) (funext fun j => by
    rw [weighted _ _ j (fun c => ink (c x) * ink (c y)),physical_moment R.D.meet.gap e])

theorem charge_decay (R : Run) [NeZero R.m] (s : 2*R.m < N)
    (r : R.D.r = Ratio d R.D.c R.D.x R.D.y R.D.s) (h : 3 ≤ L) (ht : 0 < R.t)
    {b : d ≤ 3} {f : Gas.Activities d N L} (a : Rich R.D.c b (Gas.activities f))
    (i : Realized R f) {u v : ℝ} (g : u ∈ zone (32*R.D.c)) (t : v ∈ zone (32*R.D.c))
    (p : u < v) (l : 1 ≤ (L:ℝ)*|v-u|) (m : 2 ≤ d) (c : 1000000 ≤ R.D.c)
    (z : Favor R.D.meet (Gas.remainder b (Gas.activities f)) u v)
    {F : Z8.Box d L → ℝ} (q : Slow d L F) {x y : Sites d L} (e : x ≠ y) :
    |Z8.charged R.m R.t R.time (Z8.field R.m R.t (atU R v)) x y R.K| ≤
      fading L (F x-F y) := by
  rw [color_moment R s r h ht a.toDiagram i v t e,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (intervals R.D.meet).1).trans ?_
  refine odd_small R.D.meet m c a g t z l q x y (fun i j => ink i.1 * ink j.1) ?_ ?_
  · intro j k
    cases j.1 <;> cases k.1 <;> norm_num [ink]
  intro j k
  rw [mirror,ite_eq_left (sub_pos.mpr p)]
  cases e : k.1 <;> simp [ink,Tri.flip,e,Tri.swap]

end Period
end HH
