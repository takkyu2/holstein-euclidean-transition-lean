module

public import Holstein.TrunkDetach
public import Holstein.TrunkInvoice

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable [NeZero L] {i j : Fin d} {F : Glow.Field d L} {q : Loop.Tile d L ℤ}
variable {k : ℝ} {p : List (Finset (Sites d L))} {u : Loop.Chain d L ℤ}
    {G : Glow.Field d L}
variable {a c : Token d L} {l : List (Token d L)}

theorem Scheme.invoice (s : Scheme b k q G X l Y)
    (h : Bill b (load q) (l.map Token.core) Y x A) :
    A.Nonempty ∧ A ⊆ X ∧ near x (rank b (load q) A) A ∧ Tight b (load q) (neutral q) A ∧
    (Y=∅ ∧ A ∈ l.map Token.core ∧ exposed b (load q) (l.map Token.core) A ∨ A=Y) := by
  unfold Bill at h
  split at h
  next j =>
    obtain ⟨a,y,e⟩ := h
    obtain ⟨u,v,_,_,p,_⟩ := s.scan.output a
    exact ⟨v,u,y,p,Or.inl ⟨j,a,e⟩⟩
  next j =>
    subst A
    have t := nonempty_iff_ne_empty.mpr j
    obtain ⟨z,g⟩ := t
    have a := s.big ⟨z,g⟩
    have i := sep_bound z x
    have := outer_pos (rank b (load q) Y)
    exact ⟨⟨z,g⟩,s.scan.remainder.1,⟨z,g,by omega⟩,s.scan.remainder.2.1,Or.inr rfl⟩

omit [NeZero L] in
theorem neutral_trim (h : B ⊆ A) :
    neutral (Loop.trim q A) B ↔ neutral q B := by
  unfold neutral
  have v (i j) : ∑ x ∈ B, Loop.trim q A i j x = ∑ x ∈ B, q i j x :=
    sum_congr rfl fun _ t => ite_eq_left (h t)
  simp only [v]

omit [NeZero L] in
theorem Tight.trim (h : Tight b μ (neutral q) A) : Tight b μ (neutral (Loop.trim q A)) A :=
  fun _ j e w g => h _ j e w ((neutral_trim j).mp g)

end Trunk
end HH
