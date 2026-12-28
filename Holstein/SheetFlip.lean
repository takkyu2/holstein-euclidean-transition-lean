module

public import Holstein.SheetPartial

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}
    {A : Finset (Sites d L)} {x : Config d N L} {φ : Sites d L → Bool}


open scoped Classical

omit [NeZero L] in
theorem trouble (w r : ℝ) (x : Config d N L) (φ : Sites d L → Bool) :
    troubled w (repaint r φ x) = troubled w x := by
  have e (i : Tri.Spin N) : Tri.opposite w (mirror r N i).1 ↔ Tri.opposite w i.1 := by
    rcases i with ⟨b,j⟩
    cases b <;> unfold mirror Tri.opposite <;> split <;> split <;>
      simp [Tri.flip,Tri.swap,Tri.turn]
  ext i
  rw [troubled,troubled,mem_filter,mem_filter]
  cases f : φ i <;> simp [repaint,f,e]

def toggle (b : d ≤ 3) (w r : ℝ) (i : Sites d L) (t : Sample d N L) : Sample d N L :=
  (repaint r (groupAt b w i t) t.1,t.2)

theorem twice (b : d ≤ 3) (w r : ℝ) (i : Sites d L) :
    Function.Involutive (toggle (N:=N) b w r i) := by
  intro t
  have g : groupAt b w i (toggle b w r i t) = groupAt b w i t := by
    simp only [groupAt,toggle,trouble]
  rw [toggle,g]
  exact Prod.ext (repaint_twice ..) rfl

def flipAt (b : d ≤ 3) (w r : ℝ) (o : Sites d L) : Equiv.Perm (Sample d N L) where
  toFun := toggle b w r o
  invFun := toggle b w r o
  left_inv := twice _ _ _ _
  right_inv := twice _ _ _ _

theorem distant {i j : Sites d L} {b : d ≤ 3} {w : ℝ} (r) (t : Sample d N L)
    (h : ¬onNet b w i j t) :
    (flipAt b w r j t).1 i = t.1 i ∧
      (flipAt b w r j t).1 j = mirror r N (t.1 j) :=
  ⟨ite_eq_right (decide_eq_true_iff.not.mpr h),
    ite_eq_left (decide_eq_true (stay (grid b L).stars (troubled w t.1 ∪ t.2) j))⟩

end Sheet
end HH
