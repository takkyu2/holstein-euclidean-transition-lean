module

public import Holstein.MaskShare

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d N L : ℕ} [NeZero N] [NeZero L]

open Wall Wall.Model Tri

omit [NeZero N] in
theorem tray_run (R : Run) (u : ℝ) {V : Type} [Fintype V] (x : V → Tri.Spin N) :
    tray R u x = massW R u x := rfl

theorem color_weight (R : Run) [NeZero R.m] (s : 2*R.m < N)
    (r : R.D.r = Ratio d R.D.c R.D.x R.D.y R.D.s) (h : 3 ≤ L) (ht : 0 < R.t)
    {b : d ≤ 3} {f : Gas.Activities d N L} (a : Gas.Diagram R.D.c b (Gas.activities f))
    (i : Realized R f) (u : ℝ) (p : u ∈ zone (32*R.D.c))
    (c : Sites d L → Color) :
    (∑ y : Sites d L → Dial N,
      (law R.D.meet (Gas.remainder b (Gas.activities f)) u).w (dialAt c y)) =
      Z8.sampleAt d R.m L R.t R.time (Z8.field R.m R.t (atU R u)) R.K (fullMask (wc R.D.x R.D.y) c) := by
  have z := exact_color R s ht h u c
  simp_rw [tray_run,share_trace R s r h ht a i u p] at z
  rw [← Complex.ofReal_sum,← Finset.mul_sum] at z
  unfold Z8.sampleAt
  dsimp only
  rw [eq_div_iff (part_pos ..).ne',mul_comm]
  exact Complex.ofReal_injective z

def colorMean {m K L : ℕ} (w : ℝ) (g : (Sites d L → Color) → ℝ) (x : Basis (Z8.Index d m L) K) :=
  ∑ c, fullMask w c x * g c

theorem color_average (R : Run) [NeZero R.m] (s : 2*R.m < N)
    (r : R.D.r = Ratio d R.D.c R.D.x R.D.y R.D.s) (h : 3 ≤ L) (ht : 0 < R.t)
    {b : d ≤ 3} {f : Gas.Activities d N L} (a : Gas.Diagram R.D.c b (Gas.activities f))
    (i : Realized R f) (u : ℝ) (p : u ∈ zone (32*R.D.c))
    (g : (Sites d L → Color) → ℝ) :
    (law R.D.meet (Gas.remainder b (Gas.activities f)) u).avg (fun z => g (fun j => (z j).1)) =
      Z8.sampleAt d R.m L R.t R.time (Z8.field R.m R.t (atU R u)) R.K (colorMean (wc R.D.x R.D.y) g) := by
  let q := law R.D.meet (Gas.remainder b (Gas.activities f)) u
  have y : q.avg (fun z => g (fun j => (z j).1)) =
      ∑ c, (∑ y : Sites d L → Dial N, q.w (dialAt c y))*g c := by
    rw [Dist.avg,← Equiv.sum_comp (peel (Sites d L) N),Fintype.sum_prod_type]
    exact sum_congr rfl fun c _ => (Finset.sum_mul univ (fun y : Sites d L → Dial N => q.w (dialAt c y)) (g c)).symm
  rw [y]
  simp only [q,color_weight R s r h ht a i u p,Z8.sampleAt,colorMean,div_mul_eq_mul_div,
    ← Finset.sum_div,Finset.sum_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..

end Period
end HH
