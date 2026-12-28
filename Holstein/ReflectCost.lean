module

public import Holstein.PureBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] [Fintype S]
variable (M : Model V S) {A D : Finset V} {a : Phase.Color}
    {δ η K R w : ℝ} {p q : Dist (V → S)}

open scoped Classical


open Phase

structure Reflects (r : Equiv.Perm S) : Prop where
  charge : ∀ x, M.site (r ∘ x) = M.site x
  rel : ∀ s t, M.cost (r s) (r t) = M.cost s t
  plus : ∀ s, M.col (r s) = .cp ↔ M.col s = .cm
  minus : ∀ s, M.col (r s) = .cm ↔ M.col s = .cp

variable {r : Equiv.Perm S}

theorem exchange_le (h : M.Reflects r) {b : Color}
    (i : ∀ s, M.col (r s) = b ↔ M.col s = a)
    (l : M.Maximizer a δ p) (t : M.Maximizer b δ q) :
    M.price a δ ≤ M.price b δ := by
  have g : M.Concentrated univ b δ (turnLaw r p) := by
    intro j w
    rw [turnLaw,Dist.push_prob]
    simp only [Function.comp_apply,ne_eq,i]
    exact l.1 j w
  have v (x : V → S) : M.energy univ (r ∘ x) = M.energy univ x := by
    have s (i : V) : shiftSite i (r ∘ x) = r ∘ shiftSite i x := rfl
    simp only [energy,bodies,s,h.charge,expense,Function.comp_apply,h.rel]
  apply le_of_mul_le_mul_left _ (size_pos V)
  rw [← M.price_formula l,← M.price_formula t]
  refine Eq.trans_le ?_ (t.2 _ g)
  rw [payoff,payoff,turn_entropy,turnLaw,Dist.pushed]
  simp only [v]

theorem reflected (h : M.Reflects r) (l : M.Maximizer .cp δ p) (t : M.Maximizer .cm δ q) :
    M.price .cm δ = M.price .cp δ :=
  le_antisymm (M.exchange_le h h.plus t l) (M.exchange_le h h.minus l t)

end Model

end Wall
end HH
