module

public import Holstein.KeelEffective
public import Holstein.TriLocal

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Glow Wall.Model
variable {d N L : ℕ} [NeZero L] [NeZero N] {j : d ≤ 3} {u v : ℝ}
    {R : Run} [NeZero R.m] {f : Gas.Activities d N L}
open scoped Classical

theorem center (a : Gas.Diagram R.D.c j (Gas.activities f)) (i : Realized R f)
    (r : R.D.r = Ratio d R.D.c R.D.x R.D.y R.D.s)
    (m : 2 ≤ d) (c : 1000000 ≤ R.D.c) (l : 3 ≤ L) (e : 600 ≤ L)
    (n : 2*(R.m+1) < N) (t : 0 < R.t) (y : Extra R) (w : Frost R.D.c)
    (g : u ∈ zone (32*R.D.c)) (h : v ∈ zone (32*R.D.c)) (q : u < v)
    (z : Tri.Favor R.D.meet (Gas.remainder j (Gas.activities f)) u v) :
    Stable j N L R v (Tri.law R.D.meet (Gas.remainder j (Gas.activities f)) v) := by
  have s : Effective j N L R v := effective j m l e n t h (Atlas.fits _) w y
  refine stable s w ?_ ?_ _ rfl rfl (Tri.sparse R.D.meet m j c a.small h)
  · intro x
    apply Complex.ofReal_injective
    rw [point_zero,tray_run]
    exact share_trace R (by omega) r l t a i v h x
  intro x
  have b := Tri.local_excess R.D.meet m j c a.small g h z q.ne' x
  simp only [Tri.opposite,ite_eq_left (sub_pos.mpr q)] at b
  exact le_trans (Wall.Dist.prob_mono _ fun _ _ h => (mem_filter.mp h).2) b

end Keel
end HH
