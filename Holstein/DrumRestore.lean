module

public import Holstein.DrumSplit

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Sea Melt
variable {L b : ℕ} [NeZero L] {x y z : Sites 2 L} {G F : Glow.Field 2 L}
    {R : Glow.Field 2 L → ℝ} {k τ : ℝ} {A B I T : Finset (Roads 2 L)}
    {C M X Y : Finset (Sites 2 L)}

open Deck Gas
open scoped Classical
variable {j₃ : 2 ≤ 3} {f : Sites 2 L → ℝ} {Q : Finset (Sites 2 L)} {p : ℝ}
    {w₀ : (Roads 2 L → ℝ) → Finset (Sites 2 L) → ℝ}

def Limited (a : Glow.Field 2 L → ℝ≥0∞) (Z : ℝ≥0∞) (w : Sites 2 L → ℝ≥0∞)
    (err : Sites 2 L → Sites 2 L → ℝ≥0∞) :=
  ∀ x y, ∑ z, a (pitch 0 (x+z) (y+z)) ≤
    volume2 L * (allowance2 (sep x y)*Z + charge (sep x y)*w x) +
    ∑ z, err (x+z) (y+z)

variable {a₀ : Glow.Field 2 L → ℝ≥0∞} {Z₀ : ℝ≥0∞}
    {w₁ : Sites 2 L → ℝ≥0∞} {α₀ : Type} {s₁ : Finset α₀}
    {f₀ : α₀ → Glow.Field 2 L → ℝ≥0∞} {g₀ : α₀ → ℝ≥0∞}
    {u₀ : α₀ → Sites 2 L → ℝ≥0∞} {e₀ : α₀ → Sites 2 L → Sites 2 L → ℝ≥0∞}
    {err : Sites 2 L → Sites 2 L → ℝ≥0∞}

theorem Limited.scale (p : Limited a₀ Z₀ w₁ err) (c : ℝ≥0∞) :
    Limited (fun D => c*a₀ D) (c*Z₀) (fun x => c*w₁ x)
      (fun x y => c*err x y) := by
  intro x y
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (p x y) bot_le).trans_eq ?_
  rw [mul_add,mul_left_comm c,mul_add,mul_left_comm c (allowance2 _),
    mul_left_comm c (charge _),mul_sum]

theorem Limited.join (p : ∀ i ∈ s₁, Limited (f₀ i) (g₀ i) (u₀ i) (e₀ i)) :
    Limited (fun D => ∑ i ∈ s₁, f₀ i D) (∑ i ∈ s₁, g₀ i) (fun x => ∑ i ∈ s₁, u₀ i x)
      (fun x y => ∑ i ∈ s₁, e₀ i x y) := by
  intro x y
  rw [sum_comm]
  refine (sum_le_sum fun i t => p i t x y).trans_eq ?_
  simp only [← mul_sum,sum_add_distrib]
  rw [sum_comm (f:=fun i z => e₀ i (x+z) (y+z))]

theorem completed (p₁ : Panel b τ R M C A B) (h : cold (Arc.strength τ)) :
    Bound (fun F => Deck.total τ R (A ∪ B) (Wave.defect F) 0)
      (Deck.total τ R (A ∪ B) 1 0)
      (fun x => Crest.bill b M x * Deck.total τ R (A ∪ B) 1 0) := by
  have w := (compact p₁.frame h).scale (Cove.scale (axes 2 L))
  simpa only [Deck.total_eq,mul_left_comm (Cove.scale (axes 2 L))
    (Crest.bill b M _)] using w

theorem restore (p₁ : Panel b τ R M C A (inside C)) (v : C ⊆ X)
    (h : cold (Arc.strength τ)) (j : 2 ≤ 3) :
    Limited (fun F => Deck.total τ R A (Wave.defect F) 0)
      (Deck.total τ R A 1 0)
      (fun x => risk b (Arc.strength τ) M X x * Deck.total τ R A 1 0)
      (fun x y => penalty j X x y * Deck.total τ R A 1 0) := by
  have i := (completed p₁ h).grow (w':=fun x => risk b (Arc.strength τ) M X x *
    Deck.total τ R (A ∪ inside C) 1 0)
    (fun _ => mul_le_mul_of_nonneg_right (bill_le ..) bot_le)
  intro x y
  apply (ENNReal.mul_le_mul_iff_left (mass_nz τ (inside C) 0) (mass_fin τ (inside C) 0)).mp
  rw [sum_mul]
  refine (sum_le_sum fun z _ => split_cost p₁ v j (x+z) (y+z)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add_left (i x y) _).trans_eq ?_
  simp only [p₁.full,add_mul,sum_mul,mul_assoc]

theorem piece (t : Wick.Faithful j₃ p w₀) (u : 3 ≤ L) (r : Melt.Rule b τ)
    (h : cold (Arc.strength τ)) (X Q : Finset (Sites 2 L)) :
    Limited (fun F => portion j₃ τ p w₀ X Q (Wave.defect F) 0)
      (portion j₃ τ p w₀ X Q 1 0)
      (fun x => risk b (Arc.strength τ) (sites j₃ X Q) X x * portion j₃ τ p w₀ X Q 1 0)
      (fun x y => penalty j₃ X x y * portion j₃ τ p w₀ X Q 1 0) := by
  have g := (restore (assemble t u le_rfl r X Q) (X:=X) sdiff_subset h j₃).scale
    (ENNReal.ofReal (Wick.price j₃ p Q))
  simp only [mul_left_comm (ENNReal.ofReal (Wick.price j₃ p Q)) (risk _ _ _ _ _),
    mul_left_comm (ENNReal.ofReal (Wick.price j₃ p Q)) (penalty _ _ _ _)] at g
  exact g

end Drum
end HH
