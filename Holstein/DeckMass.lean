module

public import Holstein.DeckBond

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

omit [NeZero L] in
theorem score_range (τ : ℝ) (B : Finset (Roads d L)) (F : Glow.Field d L) :
    (∑ _ ∈ B, -(τ^2)*2) ≤ score τ B F ∧ score τ B F ≤ 0 := by
  unfold score
  refine ⟨sum_le_sum fun i _ => mul_le_mul_of_nonpos_left ?_ (by simp [sq_nonneg]),
    sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (by simp [sq_nonneg]) ?_⟩
  · unfold Arc.cost;linarith only [neg_one_le_cos (F i)]
  exact sub_nonneg.mpr (cos_le_one _)

theorem mass_nz (τ : ℝ) (B : Finset (Roads d L)) (D : Glow.Field d L) : mass τ B D ≠ 0 := by
  let c := ∑ _ ∈ B, -(τ^2)*2
  have j : Cove.mean (axes d L) (fun _ => Rail.pos c) D ≤ mass τ B D :=
    Cove.mono _ (fun F => Rail.pos_mono (score_range τ B F).1) _
  rw [Cove.mean_const] at j
  exact ne_of_gt ((ENNReal.ofReal_pos.mpr (exp_pos c)).trans_le j)

theorem mass_bound (τ : ℝ) (B : Finset (Roads d L)) (D : Glow.Field d L) : mass τ B D ≤ 1 := by
  rw [← Cove.mean_const (axes d L) 1 D]
  exact Cove.mono _ (fun F => (Rail.pos_mono (score_range τ B F).2).trans_eq pos_zero) _

theorem mass_fin (τ : ℝ) (B : Finset (Roads d L)) (D : Glow.Field d L) : mass τ B D ≠ ⊤ :=
  ne_of_lt ((mass_bound ..).trans_lt ENNReal.one_lt_top)

theorem mass_even (τ : ℝ) (B : Finset (Roads d L)) (D : Glow.Field d L) :
    mass τ B (-D) = mass τ B D := by
  rw [mass,Cove.mean,Cove.reflect _ (bond_even τ B)];rfl

end Deck
end HH
