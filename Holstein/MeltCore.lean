module

public import Holstein.MeltWash

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Melt

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea
open Mode
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}
variable {i j : Roads d L} {r : List (Roads d L)}
    {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {r₀ : Roads d L → Mode} {R : Glow.Field d L → ℝ}

omit [NeZero L] in
theorem core_sum (j : d ≤ 3) (v : G ∈ spanOn (foot M)) (e : ∀ i, |G i| ≤ π)
    (C : Finset (Sites d L)) (σ : Roads d L → Bool) :
    ∑ i, |coreField C G σ i| ≤ 12 * Flip.count M C := by
  have w (i : Roads d L) (_ : i ∈ univ) (h : i ∉ foot (C ∩ M)) :
      |coreField C G σ i| = 0 := by
    by_cases t : i.1 ∈ C
    · have g := on_iff.mp v i (by simpa [foot,t] using h)
      simp [coreField,limitTo,vec_eval,polar,g]
    simp [coreField,limitTo,vec_eval,foot,t]
  have g (i : Roads d L) (h : i ∈ foot (C ∩ M)) : |coreField C G σ i| ≤ 4 := by
    have t : i ∈ foot C := mem_product.mpr ⟨(mem_inter.mp (mem_product.mp h).1).1,mem_univ _⟩
    rw [coreField,val_on t,polar_abs]
    exact (e i).trans pi_le_four
  rw [← sum_subset (subset_univ (foot (C ∩ M))) w]
  refine (sum_le_sum g).trans ?_
  rw [sum_const,nsmul_eq_mul,foot,card_product,card_univ,Fintype.card_fin,Nat.cast_mul,Flip.count]
  have u : (d:ℝ) ≤ 3 := by exact_mod_cast j
  linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) (C ∩ M).card)]

end Melt
end HH
