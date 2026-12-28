module

public import Holstein.WardNorm
public import Holstein.BendPairDecay
public import Holstein.SpanDistance

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Ward

open Word Matrix Product Heat Flow Macro Transport Gauge

open Phase Port Sew Relay
open Period Tri Wall Gas Product Wall.Model
variable {d N L : ℕ} [NeZero L] [NeZero N] (S : Run) [NeZero S.m] (v : ℝ) (b : d ≤ 3)
    (D : Rich S.D.c b (activities (Shard.formula (d:=d) (N:=N) (L:=L) S)))
    (k : v ∈ zone (32*S.D.c)) (h : 3 ≤ L) (a : 2 ≤ d) (t : 0 < S.t)
    (r : S.D.r = Ratio d S.D.c S.D.x S.D.y S.D.s) (n : 2*S.m < N)
variable (e : 600 ≤ L) (c : 1000000 ≤ S.D.c) {ε : ℝ} (p : Shard.Precise S ε)
    {l : ℝ} (y : v < l) (g : l ∈ zone (32*S.D.c))
    (j : Favor S.D.meet (Gas.remainder b (activities (Shard.formula (N:=N) (L:=L) S))) l v)
    (m : 1 ≤ (L:ℝ)*|v-l|)


def peak (D : Junction) := 48 * Needle.overhead D 4

theorem peak_nn (D : Junction) : 0 ≤ peak D := by unfold peak Needle.overhead;positivity

include D k h a t r n e c p y g j m in
theorem central_entry (i u : Roads d L) :
    |entry (curve S v) i u| ≤ peak S.D * exp (-(Z8.sep i.1 u.1:ℝ)/4) := by
  have q := Bend.mixed_current S v b D k h a t r n e c p y g j m
    (Z8.slow_sep h u.1) i u
  rw [entry,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),div_le_iff₀ (by norm_num)]
  unfold curve
  refine q.trans ?_
  have f := mul_le_mul_of_nonneg_left (Z8.fade_sep i.1 u.1)
    (show 0 ≤ Needle.overhead S.D 4 by unfold Needle.overhead;positivity)
  unfold peak
  linarith only [f]

include D k h a t r n e c p y g j m in
theorem low_curve (h' : 4 ≤ L) {F : Roads d L → ℝ} {u : ℝ} (w : Flat F u) :
    |curve S v F| ≤ amp d (peak S.D) * (u+toll L) * (L:ℝ)^d := by
  exact norm_bound h' b (form S v) (inv h S v) (peak_nn _)
    (central_entry S v b D k h a t r n e c p y g j m) w

end Ward
end HH
