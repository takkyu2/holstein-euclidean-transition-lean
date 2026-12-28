module

public import Holstein.MeanPenalty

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

variable {r : Equiv.Perm S}

theorem good_orientation (h : M.Control K R η r) (u : M.Concentrated D a δ p)
    (v : M.OnRim D a δ q) :
    ∃ z, M.Concentrated D a δ z ∧
      M.payoff D p + M.payoff Dᶜ q ≤
        M.payoff univ (splice z q D) + tax K R δ η a * M.area D := by
  have g := M.averaged_cost h u v
  have a₀ := M.pasted_payoff h.edge D p q
  have a₁ := M.pasted_payoff h.edge D (turnLaw r p) q
  rw [M.turn_payoff h] at a₁
  rcases le_total (M.cutCost D (splice p q D)) (M.cutCost D (splice (turnLaw r p) q D))
    with l|l
  · refine ⟨p,u,?_⟩
    unfold tax
    linarith only [a₀,g,l]
  · refine ⟨_,M.turn_concentrated h u,?_⟩
    unfold tax
    linarith only [a₁,g,l]

omit [AddCommGroup V] in
theorem card_plus (D : Finset V) : (D.card:ℝ) + (Dᶜ.card:ℝ) = size V := by
  rw [← Nat.cast_add,add_comm,card_compl_add_card]
  rfl

theorem region_upper (h : M.Control K R η r) (w : M.Maximizer a δ q)
    (u : M.Concentrated D a δ p) :
    M.payoff D p ≤ D.card * M.price a δ + tax K R δ η a * M.area D := by
  obtain ⟨z,t,v⟩ := M.trial w Dᶜ
  have f : M.Concentrated Dᶜ a δ z := fun i _ => t.1 i (mem_univ _)
  obtain ⟨y,b,s⟩ := M.good_orientation h u (M.full_rim f)
  have j := t.2 _ (M.join_constraint b f)
  rw [M.price_formula t,← card_plus D] at j
  linarith only [s,v,j]

theorem region_lower (h : M.Control K R η r) (w : M.Maximizer a δ p)
    (v : M.OnRim D a δ q) :
    ∃ z, M.Concentrated D a δ z ∧
      D.card * M.price a δ + M.payoff Dᶜ q ≤
        M.payoff univ (splice z q D) + tax K R δ η a * M.area D := by
  obtain ⟨y,l,k⟩ := M.trial w D
  have u : M.Concentrated D a δ y := fun i _ => l.1 i (mem_univ _)
  obtain ⟨z,t,b⟩ := M.good_orientation h u v
  exact ⟨z,t,(add_le_add k le_rfl).trans b⟩

end Model

end Wall
end HH
