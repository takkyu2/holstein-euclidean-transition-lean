module

public import Holstein.TrunkToken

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

structure Scheme (b : ℕ) (k : ℝ) (q : Loop.Tile d L ℤ)
    (G : Glow.Field d L) (X : Finset (Sites d L))
    (l : List (Token d L)) (Y : Finset (Sites d L)) : Prop where
  scan : Scan b (load q) (neutral q) X (l.map Token.core) Y
  parts : ∀ a ∈ l, Matches b k q G a
  left : ∃ v : Loop.Chain d L ℤ, Loop.C v = Loop.trim q Y

theorem organize (h : 3 ≤ L) (d₀ : 2 ≤ d) (d₁ : d ≤ 3) (c : k ≤ unit b)
    (g : ∀ i, |G i| ≤ π) (w : Loop.marks q ⊆ X) (e : Loop.C u = q) :
    ∃ l Y, Scheme b k q G X l Y := by
  obtain ⟨p,Y,r⟩ := scan b (load q) (neutral q) X
  obtain ⟨v,l,rfl,m⟩ := r.tokens h d₀ d₁ c g (e.trans (total_trim w).symm)
  exact ⟨l,Y,r,m,v⟩

variable (s : Scheme b k q G X l Y)
include s

theorem Scheme.plan : Plan k Y l := s.scan.plan s.parts

theorem Scheme.all : cores Y l = X := by
  ext x
  rw [in_cores,s.scan.partition]
  simp

theorem Scheme.big (g : Y.Nonempty) : L ≤ 2*outer (rank b (load q) Y)+1 := by
  obtain ⟨v,e⟩ := s.left
  apply s.scan.remainder.2.2 g
  intro _ i j
  rw [← trim_net,← e,Loop.net_C]

theorem Scheme.tight (g : a ∈ l) : Tight b (load q) (neutral q) a.core :=
  (s.scan.output (List.mem_map_of_mem g)).2.2.2.2.1

end Trunk
end HH
