module

public import Holstein.BendNow
public import Holstein.ResponseDifference

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bend

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join

open Period Tri Wall Gas Product Wall.Model
variable {d N L : ℕ} [NeZero L] [NeZero N] (S : Run) [NeZero S.m] (v : ℝ) (b : d ≤ 3)
    (D : Rich S.D.c b (activities (Shard.formula (d:=d) (N:=N) (L:=L) S)))
    (k : v ∈ zone (32*S.D.c)) (h : 3 ≤ L) (a : 2 ≤ d) (t : 0 < S.t)
    (r : S.D.r = Ratio d S.D.c S.D.x S.D.y S.D.s) (n : 2*S.m < N)
variable (e : 600 ≤ L) (c : 1000000 ≤ S.D.c) {ε : ℝ} (p : Shard.Precise S ε)
    {l : ℝ} (y : v < l) (g : l ∈ zone (32*S.D.c))
    (j : Favor S.D.meet (Gas.remainder b (activities (Shard.formula (N:=N) (L:=L) S))) l v)
    (m : 1 ≤ (L:ℝ)*|v-l|) {f : Sites d L → ℝ} (z : Slow d L f)
    (i u : Roads d L)


theorem common (F G : Roads d L → ℝ) :
    onReal (finiteZ S v F) 0 = onReal (finiteZ S v G) 0 := by
  simp only [onReal,finiteZ,Complex.ofReal_zero,cutFlux,at_origin]

include D k h a t r n e c p y g j m z

theorem mixed_current :
    |curvature (finiteZ S v (Needle.probe i u false)) -
      curvature (finiteZ S v (Needle.probe i u true))| ≤
        32*(2*Needle.overhead S.D 4 * fading L (f i.1 - f u.1)) := by
  have q (F) : Differentiable ℂ (finiteZ (d:=d) (L:=L) S v F) :=
    finite_diff _ _ _ _ (peierls_holo _) (fun _ => 1) _
  have g' : 0 < onReal (finiteZ S v (Needle.probe i u false)) 0 :=
    (exp_pos _).trans_le (cut_real _ _ _ _ _ _ _).2
  refine gap_estimate (q _) (q _) (even_cut _ _ _ _ _ _) (even_cut _ _ _ _ _ _) g'
    (common S v _ _) ?_
  intro s hs
  rw [standard S v b D k h a t r n,standard S v b D k h a t r n _ s,
    common S v (Needle.probe i u true) (Needle.probe i u false),← mul_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos g']
  exact mul_le_mul_of_nonneg_left (Needle.loss S v b D k h e a c t p i u hs y g j m z) g'.le

end Bend
end HH
