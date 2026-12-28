module

public import Holstein.GroveToken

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
variable [NeZero L] {M M' : Finset (Sites d L)}
variable {u v w : ℝ} {C₀ : Finset (Roads d L)}
variable {a c : Token d L} {p q : List (Token d L)} {O : Glow.Field d L → ℝ≥0∞}

def cores (M : Finset (Sites d L)) : List (Token d L) → Finset (Sites d L)
  | [] => M
  | a::p => a.core ∪ cores M p

def regions (M : Finset (Sites d L)) : List (Token d L) → Finset (Finset (Roads d L))
  | [] => {foot M}
  | a::p => insert (foot a.core) (regions M p)

section
omit [NeZero L]

theorem in_cores : x ∈ cores M p ↔ x ∈ M ∨ ∃ a ∈ p, x ∈ a.core := by
  induction p with
  | nil => simp [cores]
  | cons a p ih => simp only [cores,mem_union,ih,List.mem_cons,or_and_right,exists_or,exists_eq_left];tauto

theorem in_regions : A ∈ regions M p ↔ A = foot M ∨ ∃ a ∈ p, A = foot a.core := by
  induction p with
  | nil => simp [regions]
  | cons a p ih => simp only [regions,mem_insert,ih,List.mem_cons,or_and_right,exists_or,exists_eq_left];tauto

theorem regions_sub (h : A ∈ regions M p) : A ⊆ foot (cores M p) := by
  intro e g
  refine mem_product.mpr ⟨in_cores.mpr ?_,mem_univ _⟩
  rcases in_regions.mp h with rfl|⟨a,u,rfl⟩
  · exact Or.inl (mem_product.mp g).1
  exact Or.inr ⟨a,u,(mem_product.mp g).1⟩

end

theorem Token.far.clean (h : a.far (cores M p)) (j : A ⊆ a.zone) :
    Clean (regions M p) A :=
  fun _ e => Or.inr (h.away.mono (regions_sub e) j)

def Before (a c : Token d L) := a.n ≤ c.n ∧ a.far c.core

structure Plan (k : ℝ) (M : Finset (Sites d L)) (p : List (Token d L)) : Prop where
  order : p.Pairwise Before
  member : ∀ a ∈ p, a.Good k ∧ a.far M

end Grove
end HH
