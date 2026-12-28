module

public import Holstein.Intensive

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


variable {N : Model V S} {v ε : ℝ}

theorem Across.increase (u : M.Across N v ε) (b : M.Maximizer a δ p) (c : N.Maximizer a δ q) :
    M.price a δ - N.price a δ - v*signal a ≤ (ε+δ)*|v| := by
  have z : N.Concentrated univ a δ p := by
    unfold Concentrated
    rw [← u.col]
    exact b.1
  have t := u.law M b.1
  have g := c.2 p z
  rw [M.price_formula b] at t
  rw [N.price_formula c] at g
  apply le_of_mul_le_mul_left _ (size_pos V)
  linarith only [g,t]

theorem Across.estimate (u : M.Across N v ε) (b : M.Maximizer a δ p) (c : N.Maximizer a δ q) :
    |M.price a δ - N.price a δ - v*signal a| ≤ (ε+δ)*|v| := by
  refine abs_le.mpr ⟨?_,u.increase M b c⟩
  have t := (u.swap M).increase N c b
  rw [abs_neg] at t
  linarith only [t]

theorem Across.lip (u : M.Across N v ε) (b : M.Maximizer a δ p) (c : N.Maximizer a δ q) :
    |M.price a δ - N.price a δ| ≤ (1+ε+δ)*|v| := by
  have r := abs_le.mp (u.estimate M b c)
  have l : |v*signal a| ≤ |v| := by
    unfold signal
    split <;> simp [abs_nonneg]
  obtain ⟨l₁,l₂⟩ := abs_le.mp l
  exact abs_le.mpr ⟨by linarith only [l₁,r.1],by linarith only [l₂,r.2]⟩

end Model

end Wall
end HH
