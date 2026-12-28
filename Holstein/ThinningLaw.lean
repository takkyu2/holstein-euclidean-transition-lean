module

public import Holstein.Thinning

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas.Net

open Wall

open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : Net V} {w : Finset V → ℝ} {p : ℝ} {A B C D : Finset V} {i j : V}

def ticket (p : ℝ) (w : Finset V → ℝ) (A : Finset V) :=
  coin p A * partition (inflate p w) A

theorem sum_ticket (hp : 0 < p) (w : Finset V → ℝ) :
    ∑ A, ticket p w A = partition w univ := by
  have r (A : Finset V) : ticket p w A =
      ∑ B, (if B ⊆ A then coin p A else 0) * inflate p w B := by
    simp only [ticket,partition,ite_mul,zero_mul,← sum_filter,mul_sum]
    rw [show (univ.filter fun B => B ⊆ A) = A.powerset by ext; simp]
  simp_rw [r]
  rw [sum_comm,partition,powerset_univ]
  exact sum_congr rfl fun B _ => by
    rw [← sum_mul,required,inflate,mul_div_cancel₀ _ (pow_pos hp _).ne']

omit [Fintype V] in
theorem light_inflate (h : G.Light w) (hp : 0 < p)
    (r : ∀ B, |w B| ≤ (dilute*p)^B.card) : G.Light (inflate p w) := by
  refine ⟨by simp [inflate,h.vac],fun A B g => ?_,fun A => ?_⟩
  · rw [inflate,inflate,inflate,h.factor _ _ g,
      card_union_of_disjoint (Disjoint.mono_left (G.extend _) g),pow_add,div_mul_div_comm]
  rw [inflate,abs_div,abs_of_pos (pow_pos hp _),div_le_iff₀ (pow_pos hp _),← mul_pow]
  exact r A

theorem ticket_nn (hp : 0 < p) (hl : p ≤ 1) (h : G.Light (inflate p w)) (A : Finset V) :
    0 ≤ ticket p w A := mul_nonneg (coin_nn hp hl _) (G.healthy h A).1.le

end Gas.Net
end HH
