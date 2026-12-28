module

public import Holstein.GrovePath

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

theorem Plan.tail (h : Plan k M (a::p)) : Plan k M p :=
  ⟨(List.pairwise_cons.mp h.order).2,fun _ g => h.member _ (List.mem_cons_of_mem _ g)⟩

theorem Plan.head (h : Plan k M (a::p)) : a.Good k ∧ a.far (cores M p) := by
  obtain ⟨u,e⟩ := h.member a List.mem_cons_self
  refine ⟨u,fun x g => ?_⟩
  rcases in_cores.mp g with w|⟨c,b,w⟩
  · exact e x w
  exact ((List.pairwise_cons.mp h.order).1 c b).2 x w

theorem Token.far.zones (j : a.n = c.n) (h : a.far c.core) (g : c.Good k) :
    Disjoint a.zone c.zone := by
  rw [disjoint_left]
  intro e u v
  have p := (mem_filter.mp u).2
  have q := (mem_filter.mp v).2
  have t := Loop.triangle a.z e.1 c.z
  rw [Loop.reverse a.z e.1] at t
  have w := h c.z g.center
  rw [← j] at q
  omega

def Fresh (B : Finset (Roads d L)) (N : ℕ) (p : List (Token d L)) :=
  ∀ a ∈ p, N ≤ a.n ∧ (N = a.n → Disjoint B a.zone)

theorem Plan.fresh (h : Plan k M (a::p)) (t : Fresh B a.n (a::p)) (e : A ⊆ a.zone) :
    Fresh (B ∪ A) a.n p := by
  intro c g
  have b := t c (List.mem_cons_of_mem _ g)
  exact ⟨b.1,fun y => disjoint_union_left.mpr ⟨b.2 y,Disjoint.mono_left e
    (Token.far.zones y ((List.pairwise_cons.mp h.order).1 c g).2 (h.tail.member c g).1)⟩⟩

end Grove
end HH
