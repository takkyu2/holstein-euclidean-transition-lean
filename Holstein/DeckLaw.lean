module

public import Holstein.DeckAngle
public import Holstein.DeckSurcharge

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
variable {R : Glow.Field d L → ℝ} {r w : Sites d L → ℝ≥0∞} {c t₀ j₀ : ℝ≥0∞}
variable (f : Panel b τ R M C A B)
include f

omit f [NeZero L] in
theorem risk_weight (D : Glow.Field d L) (b : ℕ) (k : ℝ) (M C : Finset (Sites d L)) :
    weighted D (risk b k M C) = 2*weighted D (Crest.bill b M) + weighted D (fine k C) := by
  unfold risk
  rw [weight_add,Crest.weighted_mul]

theorem Panel.restore :
    Crest.Law b (Arc.strength τ) (fun F => total τ R A (Wave.defect F) 0)
      (total τ R A 1) (fun x => risk b (Arc.strength τ) M C x * total τ R A 1 0) := by
  refine ⟨fun g h => f.endpoints g h,?_⟩
  intro D h
  have q := f.law.twist h
  rw [f.full,f.full,f.full,mass_even,weight_right,
    ← mul_assoc (weighted D _)] at q
  have i : ENNReal.ofReal (amount τ B D) ≤ 1 :=
    (ENNReal.ofReal_le_ofReal (amount_bound h B)).trans_eq ENNReal.ofReal_one
  have y := adjust (mass_nz τ B 0) (mass_fin τ B 0) (mass_pay h B) i (length_le h f.strength)
    (fine_cover f.cover τ D) q
  rw [weight_right,risk_weight,add_mul,mul_assoc 2 (weighted D _)]
  exact y

end Deck
end HH
