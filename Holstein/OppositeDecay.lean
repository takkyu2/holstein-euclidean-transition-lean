module

public import Holstein.OppositeCluster
public import Holstein.OppositeInvariance

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}
variable {d N L : ℕ} [NeZero L] [NeZero N]
variable {E : Correction d N L} {u v : ℝ}
variable (p : Meeting c H x y s)
open scoped Classical
open Gas Web
variable {w : ℝ} {b : d ≤ 3} {A : Finset (Z8.Box d L)} {o i j : Z8.Box d L}
    {z : Config d N L} {φ : Z8.Box d L → Bool}
variable {W : Activities d N L}

theorem joint_same (D : Rich c b W) (h : v ∈ zone (32*c))
    (w : ℝ) (j : Z8.Box d L) (t : Sample d N L) :
    (add_marks p D h).w (switchAt b w j t) = (add_marks p D h).w t :=
  invariant p D h (flag_on _ (troubled w t.1 ∪ t.2) j)

def fading (L : ℕ) (r : ℝ) := 2*exp (-(L:ℝ)/4) + exp (-r)

theorem odd_small (m : 2 ≤ d) (hc : 1000000 ≤ c)
    (D : Rich c b W) (g : u ∈ zone (32*c)) (h : v ∈ zone (32*c))
    (a : Favor p (Gas.remainder b W) u v) (l : 1 ≤ (L:ℝ)*|v-u|)
    {f : Z8.Box d L → ℝ} (q : Slow d L f) (i j : Z8.Box d L)
    (F : Spin N → Spin N → ℝ) (n : ∀ x y, |F x y| ≤ 1)
    (k : ∀ x y, F x (mirror (v-u) N y) = -F x y) :
    |(law p (Gas.remainder b W) v).avg (fun z => F (z i) (z j))| ≤
      fading L (f i - f j) := by
  let P := add_marks p D h
  have C (z : Config d N L) (B) :
      (D.marks h z).prob (fun A => B ⊆ A) ≤ (3*dust)^B.card :=
    Net.draw_sparse ..
  rw [← Dist.extend_avg _ (D.marks h),fading,neg_sub]
  refine (P.odd_average (fun t => F (t.1 i) (t.1 j)) (fun _ => n _ _)
    (onNet b (v-u) i j) (switchAt b (v-u) j) (joint_same p D h _ j) ?_).trans
      (network_bound p m b hc D.small g h a l C q i j)
  intro t r
  rw [unmoved t r,changed,k]

end Tri
end HH
