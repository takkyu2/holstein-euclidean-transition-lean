module

public import Holstein.Constrained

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

def price (a : Phase.Color) (δ : ℝ) :=
  sSup {z | ∃ p, M.Concentrated univ a δ p ∧ M.payoff univ p = z} / size V

theorem price_formula (h : M.Maximizer a δ p) :
    M.payoff univ p = size V * M.price a δ := by
  have g : IsGreatest {z | ∃ p, M.Concentrated univ a δ p ∧ M.payoff univ p = z}
      (M.payoff univ p) := by
    refine ⟨⟨_,h.1,rfl⟩,?_⟩
    rintro _ ⟨q,e,rfl⟩
    exact h.2 _ e
  rw [price,g.csSup_eq,mul_div_cancel₀ _ (size_pos _).ne']

theorem max_shift (h : M.Maximizer a δ p) (g : V) :
    M.Maximizer a δ (shiftLaw g p) :=
  ⟨M.concentrated_shift h.1 g,fun q e => (h.2 q e).trans_eq (M.pay_shift g p).symm⟩

theorem trial (h : M.Maximizer a δ p) (D : Finset V) :
    ∃ q, M.Maximizer a δ q ∧ D.card * M.price a δ ≤ M.payoff D q := by
  have u := M.cover_payoff D p
  rw [M.price_formula h] at u
  have k : (∑ _ : V, (D.card:ℝ)*M.price a δ) ≤ ∑ g, M.payoff D (shiftLaw g p) := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    unfold size at u
    rwa [mul_left_comm] at u
  obtain ⟨g,_,r⟩ := exists_le_of_sum_le univ_nonempty k
  exact ⟨_,M.max_shift h g,r⟩

end Model

end Wall
end HH
