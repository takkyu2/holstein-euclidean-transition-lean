module

public import Holstein.OppositeFlip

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

abbrev Sample (d N L : ℕ) := Config d N L × Finset (Z8.Box d L)

def groupAt (b : d ≤ 3) (w : ℝ) (o : Z8.Box d L) (t : Sample d N L) :=
  Web.flag (grid b L).stars (troubled w t.1 ∪ t.2) o

def revise (b : d ≤ 3) (w : ℝ) (o : Z8.Box d L) (t : Sample d N L) : Sample d N L :=
  (repaint w (groupAt b w o t) t.1, t.2)

omit [NeZero N] in
theorem invol (b : d ≤ 3) (w : ℝ) (o : Z8.Box d L) : Function.Involutive
    (revise (N:=N) b w o) := by
  intro t
  have r : groupAt b w o (revise b w o t) = groupAt b w o t := by
    simp only [groupAt,revise,same_trouble]
  rw [revise,r]
  exact Prod.ext (repaint_twice ..) rfl

def switchAt (b : d ≤ 3) (w : ℝ) (o : Z8.Box d L) : Equiv.Perm (Sample d N L) where
  toFun := revise b w o
  invFun := revise b w o
  left_inv := invol b w o
  right_inv := invol b w o

omit [NeZero N] in
theorem changed (b : d ≤ 3) (w : ℝ) (o : Z8.Box d L) (t : Sample d N L) :
    (switchAt b w o t).1 o = mirror w N (t.1 o) := by
  change (if groupAt b w o t o then mirror w N (t.1 o) else t.1 o) = _
  exact ite_eq_left (decide_eq_true (stay (grid b L).stars (troubled w t.1 ∪ t.2) o))

omit [NeZero N] in
theorem unmoved (t : Sample d N L) (a : ¬ onNet b w i o t) :
    (switchAt b w o t).1 i = t.1 i :=
  by
    change (if groupAt b w o t i then mirror w N (t.1 i) else t.1 i) = _
    exact ite_eq_right (by simpa [groupAt,Web.flag,onNet] using a)

end Tri
end HH
