module

public import Holstein.GlobeFuture
public import Holstein.LoopSmooth

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Grove

open scoped ENNReal
open Period Z8 Wave Glow Globe
variable {d L r R N : ℕ} {x y z : Sites d L} {i j : Fin d}
    {A B C D : Finset (Roads d L)} {S T : Finset (Finset (Roads d L))}
    {U V : Glow.Field d L → ℝ} {F G H : Glow.Field d L}
    {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}
    {l o : List (Sites d L)} {k m δ s t : ℝ}

def respects (A B : Finset (Roads d L)) := A ⊆ B ∨ Disjoint A B

def Clean (S : Finset (Finset (Roads d L))) (B : Finset (Roads d L)) :=
  ∀ A ∈ S, respects A B

def Nested (S : Finset (Finset (Roads d L))) :=
  ∀ A ∈ S, ∀ B ∈ S, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

theorem Nested.insert (h : Nested S) (e : Clean S A) : Nested (insert A S) := by
  intro B b C c
  rcases mem_insert.mp b with rfl|v <;> rcases mem_insert.mp c with rfl|u
  · exact Or.inl (Subset.refl _)
  · rcases e _ u with q|q
    · exact Or.inr (Or.inl q)
    exact Or.inr (Or.inr q.symm)
  · rcases e _ v with q|q
    · exact Or.inl q
    exact Or.inr (Or.inr q)
  exact h B v C u

def close (S : Finset (Finset (Roads d L))) (A : Finset (Roads d L)) :=
  A ∪ (S.filter fun B => ¬Disjoint B A).biUnion id

theorem within (S : Finset (Finset (Roads d L))) (A : Finset (Roads d L)) :
    A ⊆ close S A := subset_union_left

theorem close_mem {e : Roads d L} :
    e ∈ close S A ↔ e ∈ A ∨ ∃ B ∈ S, ¬Disjoint B A ∧ e ∈ B := by
  simp [close,and_assoc]

theorem Nested.clean (h : Nested S) (A : Finset (Roads d L)) : Clean S (close S A) := by
  intro B b
  by_cases p : Disjoint B (close S A)
  · exact Or.inr p
  left
  obtain ⟨e,g,u⟩ := not_disjoint_iff.mp p
  rcases close_mem.mp u with v|⟨C,c,j,r⟩
  · exact fun _ a => close_mem.mpr (Or.inr ⟨B,b,not_disjoint_iff.mpr ⟨e,g,v⟩,a⟩)
  rcases h B b C c with t|t|t
  · exact fun _ a => close_mem.mpr (Or.inr ⟨C,c,j,t a⟩)
  · exact fun _ a => close_mem.mpr (Or.inr ⟨B,b,fun y => j (Disjoint.mono_left t y),a⟩)
  exact (disjoint_left.mp t g r).elim

end Grove
end HH
