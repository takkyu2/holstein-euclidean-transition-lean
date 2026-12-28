module

public import Holstein.ArcWalk
public import Holstein.HarmonicAverage

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}
variable {d b n L : ℕ} [NeZero L] [NeZero b] [NeZero n]
variable {E : Correction d (b*n) L} {u v r : ℝ}
variable (p : Meeting c H x y s)


theorem along_path (m : 2 ≤ d) (m' : d ≤ 3) {η : ℝ} (e : 0 < η)
    (j : Adequate b η c) (f : Tight b (η/6)) (a : Small c E)
    (g : u ∈ zone (32*c)) (h : v ∈ zone (32*c)) (t : Favor p E u v) (w : u < v)
    {z : ℕ → Z8.Box d L} {k : ℕ} (q : Hike z k) :
    1 - k^2 * η ≤ (law p E v).avg (Period.align (z 0) (z k)) := by
  let l := law p E v
  let r := fun (x : Config d (b*n) L) j => arg (x (z j)).2
  have y : l.avg (fun x => 1-Period.align (z 0) (z k) x) ≤
      l.avg (fun x => k * ∑ i ∈ range k, (1-cos (r x (i+1)-r x i))) :=
    l.le fun x _ => cos_chain (r x) k
  rw [l.sub,l.const,l.scale,l.sum] at y
  have bnd : ∑ i ∈ range k, l.avg (fun x => 1-cos (r x (i+1)-r x i)) ≤ ∑ _ ∈ range k, η := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨o,p'⟩ := q i (mem_range.mp hi)
    rw [l.sub,l.const,sub_le_comm]
    rcases p' with h'|h'
    · have y := aligned p m m' e j f a g h t w (z i) o
      rw [← h'] at y
      refine y.trans_eq (l.eq fun x _ => ?_)
      unfold gap
      exact (Real.cos_neg _).symm.trans (by rw [neg_sub])
    have y := aligned p m m' e j f a g h t w (z (i+1)) o
    rw [← h'] at y
    exact y
  rw [sum_const,card_range,nsmul_eq_mul] at bnd
  rw [sub_le_comm]
  exact y.trans ((mul_le_mul_of_nonneg_left bnd (Nat.cast_nonneg _)).trans_eq (by ring))

end Tri
end HH
