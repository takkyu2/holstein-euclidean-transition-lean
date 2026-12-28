module

public import Holstein.GroveStack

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

abbrev Chosen (S : Finset (Finset (Roads d L))) (a : Token d L)
    (k : ℝ) (U : Glow.Field d L → ℝ) :=
  Stage S a.z (outer a.n) (count a.n) k U a.move a.wet

theorem Stack.choose (r : Stack M (a::p) S B u k a.n P U)
    (q : Plan k M (a::p)) (d₀ : 1 ≤ d) :
    ∃ A l, Chosen S a k U A l ∧ foot a.core ⊆ A := by
  obtain ⟨g,t⟩ := q.head
  have e : a.z ∈ cores M (a::p) := mem_union_left _ g.center
  obtain ⟨A,l,w,j⟩ := make_stage d₀ r.law.tree r.safe e (inner_pos a.n)
    (by have := g.positive;unfold count;omega) (room g.positive) g.small g.held
    (span_in g.inside g.shift)
    (fun A v h b => r.law.sep A v (clean_ins.mpr ⟨Or.inl (g.inside.trans h),t.clean b⟩)) k
  exact ⟨A,l,w,g.inside.trans j⟩

theorem foot_nonempty (h : 1 ≤ d) (g : a.Good k) : (foot a.core).Nonempty :=
  ⟨(a.z,⟨0,h⟩),mem_product.mpr ⟨g.center,mem_univ _⟩⟩

theorem Token.Good.contract (g : a.Good k) (h : 1024 ≤ k) :
    2*(12*k*(‖a.move‖+‖a.wet‖)/2^count a.n)^2 ≤ slack a.n := by
  rw [mul_assoc 12]
  have : 0 ≤ k := by linarith
  exact fits g.positive (by positivity) g.norm

end Grove
end HH
