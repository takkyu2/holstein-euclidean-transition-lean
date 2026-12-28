module

public import Holstein.TrunkModel

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r s D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable [NeZero L] {i j : Fin d} {F : Glow.Field d L} {q : Loop.Tile d L ℤ}
variable {k : ℝ} {p : List (Finset (Sites d L))} {u : Loop.Chain d L ℤ}
    {G : Glow.Field d L}
variable {a c : Token d L} {l : List (Token d L)}

theorem Scan.tokens (t : Scan b (load q) (neutral q) X p Y)
    (h : 3 ≤ L) (d₀ : 2 ≤ d) (d₁ : d ≤ 3) (c : k ≤ unit b) (g : ∀ i, |G i| ≤ π)
    (e : Loop.C u = Loop.trim q X) :
    (∃ v : Loop.Chain d L ℤ, Loop.C v = Loop.trim q Y) ∧
    ∃ l : List (Token d L), l.map Token.core = p ∧ ∀ a ∈ l, Matches b k q G a := by
  induction t generalizing u with
  | done => exact ⟨⟨_,e⟩,[],rfl,by simp⟩
  | @next X A Y p r _ ih =>
    have t := r.is
    have w := t.toReady.closed h (e ▸ Loop.C_closed u)
    obtain ⟨z,i⟩ := t.live
    obtain ⟨a,j,_,m⟩ := realize h d₀ d₁ c g i w t.good rfl t.small
    obtain ⟨v,_,f,_⟩ := m.lift
    rw [j] at f
    have y : Loop.C (u-v) = Loop.trim q (X \ A) := by
      rw [Loop.C_sub,e,f,trim_minus t.sub]
    obtain ⟨b,l,s,r'⟩ := ih y
    refine ⟨b,a::l,by rw [List.map_cons,j,s],fun v p => ?_⟩
    rcases List.mem_cons.mp p with rfl|p'
    · exact m
    exact r' _ p'

theorem Matches.precedes (u : Matches b k q G a) (v : Matches b k q G c)
    (e : Trunk.precedes b (load q) a.core c.core) : Before a c := by
  refine ⟨by rw [u.grade,v.grade];exact e.1,fun x i => ?_⟩
  rw [u.grade]
  exact e.2.2 _ u.good.center _ i

theorem Scan.plan (t : Scan b (load q) (neutral q) X (l.map Token.core) Y)
    (m : ∀ a ∈ l, Matches b k q G a) : Plan k Y l := by
  constructor
  · have e := List.pairwise_map.mp t.order
    exact e.imp_of_mem fun {a c} i j h => (m a i).precedes (m c j) h
  intro a i
  have e := t.output (List.mem_map_of_mem i)
  refine ⟨(m a i).good,fun x j => ?_⟩
  rw [(m a i).grade]
  exact e.2.2.2.2.2.1 _ (m _ i).good.center _ (mem_union_right _ j)
    (disjoint_right.mp e.2.2.2.2.2.2 j)

end Trunk
end HH
