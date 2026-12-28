module

public import Holstein.TrunkScheme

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

def near (x : Sites d L) (n : ℕ) (A : Finset (Sites d L)) :=
  ∃ y ∈ A, sep y x ≤ 8*outer n

def exposed (b : ℕ) (μ : Sites d L → ℕ) (p : List (Finset (Sites d L))) (A : Finset (Sites d L)) :=
  ∀ B ∈ p, B ≠ A → ∀ y ∈ B, ∀ z ∈ A, 4*outer (rank b μ B) < sep y z

theorem ordered {α : Type} {R : α → α → Prop} {l : List α} {a c : α}
    (g : l.Pairwise R) (i : a ∈ l) (j : c ∈ l) (e : a ≠ c) : R a c ∨ R c a := by
  induction l with
  | nil => simp at i
  | cons u l ih =>
    obtain ⟨h,t⟩ := List.pairwise_cons.mp g
    rcases List.mem_cons.mp i with rfl|v <;> rcases List.mem_cons.mp j with rfl|w
    · exact (e rfl).elim
    · exact Or.inl (h _ w)
    · exact Or.inr (h _ v)
    exact ih t v w

theorem reaches (g : near x n A) (h : diam A ≤ outer n) (e : n < m)
    (j : y ∈ B) (i : z ∈ A) (u : sep y z ≤ 4*outer m) : near x m B := by
  obtain ⟨v,f,p⟩ := g
  have t := (dist_le i f).trans h
  have a := Loop.triangle z v x
  have c := Loop.triangle y z x
  have w := outer_space e
  exact ⟨y,j,by omega⟩

theorem Scan.watch {N : Finset (Sites d L) → Prop} (u : Scan b μ N X p Y)
    (e : ∃ A ∈ p, near x (rank b μ A) A) :
    ∃ A ∈ p, near x (rank b μ A) A ∧ exposed b μ p A ∧
      ∀ B ∈ p, near x (rank b μ B) B → rank b μ B ≤ rank b μ A := by
  classical
  let T := p.toFinset.filter fun B => near x (rank b μ B) B
  have v : T.Nonempty := by
    obtain ⟨A,g,f⟩ := e
    exact ⟨A,mem_filter.mpr ⟨List.mem_toFinset.mpr g,f⟩⟩
  obtain ⟨A,t,h⟩ := exists_max_image T (rank b μ) v
  obtain ⟨i,j⟩ := mem_filter.mp t
  have g := List.mem_toFinset.mp i
  have low : ∀ B ∈ p, near x (rank b μ B) B → rank b μ B ≤ rank b μ A :=
    fun B f r => h _ (mem_filter.mpr ⟨List.mem_toFinset.mpr f,r⟩)
  refine ⟨A,g,j,?_,low⟩
  intro B f r y s z a
  rcases ordered u.order f g r with o|o
  · exact o.2.2 y s z a
  rcases o.1.eq_or_lt with m|m
  · rw [← m,Loop.reverse];exact o.2.2 z a y s
  exact lt_of_not_ge fun p => m.not_ge
    (low _ f (reaches j ((diam_rank b μ _).trans (dim_outer _)) m s a p))

end Trunk
end HH
