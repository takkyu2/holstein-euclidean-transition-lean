module

public import Holstein.TrunkWatch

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

def detach (l : List (Token d L)) (A : Finset (Sites d L)) :=
  l.filter fun a => a.core ≠ A

omit [NeZero L] in
theorem detach_mem : a ∈ detach l A ↔ a ∈ l ∧ a.core ≠ A := by simp [detach]

theorem Scheme.detach (s : Scheme b k q G X l Y)
    (e : exposed b (load q) (l.map Token.core) A) :
    Plan k (A ∪ Y) (Trunk.detach l A) := by
  refine ⟨s.plan.order.filter _,fun v i => ?_⟩
  obtain ⟨j,t⟩ := detach_mem.mp i
  obtain ⟨g,h⟩ := s.plan.member _ j
  refine ⟨g,fun y f => ?_⟩
  rcases mem_union.mp f with w|w
  · rw [(s.parts _ j).grade]
    exact e _ (List.mem_map_of_mem j) t _ g.center y w
  exact h _ w

theorem Scheme.select (s : Scheme b k q G X l ∅) (i : a ∈ l)
    (e : sep x a.z ≤ outer a.n) :
    ∃ A ∈ l.map Token.core, near x (rank b (load q) A) A ∧
      exposed b (load q) (l.map Token.core) A ∧ a.n ≤ rank b (load q) A := by
  have g : near x (rank b (load q) a.core) a.core := by
    rw [← (s.parts _ i).grade]
    exact ⟨_,(s.parts _ i).good.center,by rw [Loop.reverse] at e;omega⟩
  have t : a.core ∈ l.map Token.core := List.mem_map_of_mem i
  obtain ⟨A,u,v,p,h⟩ := s.scan.watch ⟨_,t,g⟩
  exact ⟨A,u,v,p,((s.parts _ i).grade.trans_le (h _ t g))⟩

end Trunk
end HH
