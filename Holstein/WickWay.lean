module

public import Holstein.BloomGrow
public import Holstein.BoughLight
public import Holstein.LoopLift
public import Holstein.WickBounds

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wick

open Period Gas Shard Glow
variable {d L n : ℕ} [NeZero L] {v : d ≤ 3}
    {C A B Q M : Finset (Sites d L)} {x y z : Sites d L}
    {F D U V : Glow.Field d L} {e : Roads d L} {s h : ℝ}
    {P : Glow.Field d L →+ ℝ}

def incident (C : Finset (Sites d L)) := touch (streets d L) C

def close (C : Finset (Sites d L)) (F : Glow.Field d L) (h : ℝ) :=
  ∀ e ∈ incident C, |F e| ≤ h

structure Way (C : Finset (Sites d L)) (x y : Sites d L) (n : ℕ) (P : Glow.Field d L →+ ℝ) : Prop where
  bound : ∀ {F h}, 0 ≤ h → close C F h → |P F| ≤ n*h
  exact_grad : ∀ f : Sites d L → ℝ, P (grad f) = f y - f x
  integral : ∀ u : Loop.Chain d L ℤ, ∃ a : ℤ, P (Loop.lift u) = a • (2*π)

theorem start (C : Finset (Sites d L)) (x : Sites d L) : Way C x x 1 0 := by
  refine ⟨fun a _ => by simp [a],by simp,fun u => ⟨0,by simp⟩⟩

theorem Way.wait (p : Way C x y n P) : Way C x y (n+1) P := by
  refine ⟨fun a b => (p.bound a b).trans ?_,p.exact_grad,p.integral⟩
  push_cast;linarith

def read (e : Roads d L) : Glow.Field d L →+ ℝ where
  toFun F := F e
  map_zero' := rfl
  map_add' _ _ := rfl

omit [NeZero L] in
theorem turned (e : Roads d L) (u : Loop.Chain d L ℤ) :
    read e (Loop.lift u) = u e.2 e.1 • (2*π) := by rw [zsmul_eq_mul];rfl

end Wick
end HH
