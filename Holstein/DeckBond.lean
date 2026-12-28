module

public import Holstein.DeckCos

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Deck

open scoped ENNReal
open Period Wave Glow Globe Grove Trunk Rail Flip Sea Cove
variable {d L b n m N : ℕ} [NeZero L] {x y z : Sites d L}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ p t : ℝ} {u v : Loop.Chain d L ℤ}
    {i j : Roads d L} {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}

def score (τ : ℝ) (A : Finset (Roads d L)) (F : Glow.Field d L) :=
  ∑ i ∈ A, -(τ^2)*Arc.cost (F i)

def bond (τ : ℝ) (A : Finset (Roads d L)) (F : Glow.Field d L) := Rail.pos (score τ A F)

def amount (τ : ℝ) (B : Finset (Roads d L)) (D : Glow.Field d L) :=
  τ^2 * ∑ i ∈ B, (D i)^2

def mass (τ : ℝ) (B : Finset (Roads d L)) (D : Glow.Field d L) :=
  Cove.mean (axes d L) (bond τ B) D

section
omit [NeZero L]

theorem bond_eq (τ : ℝ) (A : Finset (Roads d L)) : bond τ A = Melt.chargeAt τ Aᶜ := by
  funext F
  rw [bond,score,pos_sum,Melt.chargeAt,compl_compl]

theorem bond_meas (τ : ℝ) (A : Finset (Roads d L)) : Measurable (bond τ A) := by
  rw [bond_eq];exact Melt.charge_meas ..

theorem bond_union (t : Disjoint A B) (τ : ℝ) (F : Glow.Field d L) :
    bond τ (A ∪ B) F = bond τ A F * bond τ B F := by
  rw [bond,score,sum_union t,pos_add];rfl

theorem bond_even (τ : ℝ) (A : Finset (Roads d L)) (F : Glow.Field d L) :
    bond τ A (-F) = bond τ A F := by simp [bond,score,Arc.cost]

theorem bond_period (τ : ℝ) (A : Finset (Roads d L)) (F : Glow.Field d L)
    (u : Loop.Chain d L ℤ) : bond τ A (F + Loop.lift u) = bond τ A F := by
  unfold bond score
  refine congrArg Rail.pos (sum_congr rfl ?_)
  rintro ⟨x,i⟩ _
  rw [PiLp.add_apply,Loop.lift_val,Arc.cost,cos_add_int_mul_two_pi];rfl

end

end Deck
end HH
