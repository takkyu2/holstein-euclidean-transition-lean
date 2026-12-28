module

public import Holstein.SpreadBlock

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Spread

open Period Z8 Loop
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {n m s : ℕ} {A B : ℝ} {f g h : Sites d L → ℝ} {F G : Glow.Field d L}

def node (z : Sites d L) (m : ℕ) (c : Fin d → Bool) : Sites d L :=
  fun i => if c i then z i + m • 1 else z i

def code (m : ℕ) (z x : Sites d L) (i : Fin d) : Bool := decide (m ≤ Loop.pos z i x)

theorem child_coord (w : 2*m ≤ L) (z x : Sites d L) (c : Fin d → Bool) (i : Fin d) :
    Loop.pos (node z m c) i x < m ↔ Loop.pos z i x < 2*m ∧ c i = code m z x i := by
  have h : m < L := by have := NeZero.pos L;omega
  unfold node code Loop.pos
  cases e : c i
  · simp [e];omega
  simp [e]
  rw [← sub_sub]
  have j := plus_val (x i - z i - m • 1) h
  rw [sub_add_cancel] at j
  split at j <;> omega

theorem node_near (w : 2*m ≤ L) (z : Sites d L) (c : Fin d → Bool) :
    front z m (node z m c) := by
  have h : m < L := by have := NeZero.pos L;omega
  intro i
  unfold Loop.pos node
  split <;> simp [cyclic_val,Nat.mod_eq_of_lt h]

theorem below_node (w : 2*m ≤ L) (z x : Sites d L) (c : Fin d → Bool) :
    x ∈ block m (node z m c) ↔ x ∈ block (2*m) z ∧ c = code m z x := by
  simp only [on_block,Window,child_coord w,forall_and,funext_iff]

end Spread
end HH
