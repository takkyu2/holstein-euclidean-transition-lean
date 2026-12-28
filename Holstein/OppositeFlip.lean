module

public import Holstein.ColorNet
public import Holstein.ThinningDraw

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

def mirror (w : ℝ) (N : ℕ) := if 0 < w then flip N else turn N

omit [NeZero N] in
theorem mirror_twice (w : ℝ) (x : Spin N) : mirror w N (mirror w N x) = x := by
  rcases x with ⟨a,g,v⟩
  unfold mirror
  split <;> cases a <;> simp [flip,turn,swap]

omit [NeZero N] in
theorem mirror_signal (w : ℝ) (x : Spin N) :
    signal (mirror w N x).1 = signal x.1 := by
  rcases x with ⟨a,g,v⟩
  unfold mirror
  split <;> cases a <;> rfl

omit [NeZero N] in
theorem mirror_opposite (w : ℝ) (x : Spin N) :
    opposite w (mirror w N x).1 ↔ opposite w x.1 := by
  rcases x with ⟨a,g,v⟩
  unfold mirror opposite
  split <;> cases a <;> simp [flip,turn,swap]

def repaint (w : ℝ) (φ : Z8.Box d L → Bool) (z : Config d N L) : Config d N L :=
  fun i => if φ i then mirror w N (z i) else z i

omit [NeZero L] [NeZero N] in
theorem repaint_twice (w : ℝ) (φ : Z8.Box d L → Bool) (z : Config d N L) :
    repaint w φ (repaint w φ z) = z := by
  funext i
  simp only [repaint]
  split <;> simp [mirror_twice]

omit [NeZero L] [NeZero N] in
theorem same_trouble (w : ℝ) (φ : Z8.Box d L → Bool) (z : Config d N L) :
    troubled w (repaint w φ z) = troubled w z := by
  ext i
  rw [troubled,troubled,mem_filter,mem_filter]
  cases y : φ i <;> simp [repaint,y,mirror_opposite]

end Tri
end HH
