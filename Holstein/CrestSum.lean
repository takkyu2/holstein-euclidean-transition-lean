module

public import Holstein.CrestLaw

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Crest

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea Melt
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}
variable {i j : Roads d L} {r : List (Roads d L)}
    {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {r₀ : Roads d L → Mode} {R : Glow.Field d L → ℝ}
variable {Y Z : Finset (Sites d L)} {p : Roads d L → Mode}
variable {a a' z₀ z₁ : Glow.Field d L → ℝ≥0∞} {w w' : Sites d L → ℝ≥0∞}
    {α : Type} {s : Finset α} {c : ℝ≥0∞}
    {f g : α → Glow.Field d L → ℝ≥0∞} {r₁ : α → Sites d L → ℝ≥0∞}

omit [NeZero L] in
theorem weighted_sum (D : Glow.Field d L) (s : Finset α) (r₁ : α → Sites d L → ℝ≥0∞) :
    weighted D (fun x => ∑ i ∈ s, r₁ i x) = ∑ i ∈ s, weighted D (r₁ i) := by
  unfold weighted
  simp_rw [mul_sum]
  rw [sum_comm]

theorem Law.join (p : ∀ i ∈ s, Law b k (f i) (g i) (r₁ i)) :
    Law b k (fun F => ∑ i ∈ s, f i F) (fun D => ∑ i ∈ s, g i D) (fun x => ∑ i ∈ s, r₁ i x) := by
  constructor
  · intro x y F u h
    refine (sum_le_sum (fun i t => (p i t).angle u h)).trans_eq ?_
    simp only [sum_add_distrib,← mul_sum]
  intro D t
  rw [weighted_sum,← sum_add_distrib,mul_sum]
  refine (sum_le_sum (fun i v => (p i v).twist t)).trans_eq ?_
  simp only [sum_add_distrib,← mul_sum]

theorem Law.cancel (h : c ≠ 0) (t : c ≠ ⊤)
    (p : Law b k (fun F => c*a F) (fun D => c*z₀ D) (fun x => c*w x)) :
    Law b k a z₀ w := by
  have g := p.scale c⁻¹
  simpa only [← mul_assoc,ENNReal.inv_mul_cancel h t,one_mul] using g

end Crest
end HH
