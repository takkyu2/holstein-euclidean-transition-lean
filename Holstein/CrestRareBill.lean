module

public import Holstein.CrestRareRent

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
variable {N : α → Finset (Sites d L)} {μ : α → ℝ≥0∞}

def dust (b : ℕ) := 4 * Rail.pos (-Trunk.rate b/4)

theorem Rare.invoice (a : Rare b s N μ) (j : d ≤ 3) (x : Sites d L) :
    ∑ i ∈ s, bill b (N i) x * μ i ≤ dust b * ∑ i ∈ s, μ i := by
  unfold bill
  simp_rw [sum_mul]
  rw [sum_comm]
  refine (sum_le_sum (fun C v => a.rent_le x (mem_erase.mp v).1)).trans ?_
  rw [← sum_mul,dust,mul_assoc]
  apply mul_le_mul_of_nonneg_right _ bot_le
  refine (sum_le_sum_of_subset (subset_univ _)).trans ?_
  unfold Rail.pos
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (exp_pos _).le)]
  exact (ENNReal.ofReal_le_ofReal (fare_sum j x)).trans (by norm_num)

theorem mix (j : d ≤ 3) (h : ∀ i ∈ s,
    Law b k (f i) (g i) (fun x => bill b (N i) x * g i 0))
    (p : Rare b s N (fun i => g i 0)) :
    Law b k (fun F => ∑ i ∈ s, f i F) (fun D => ∑ i ∈ s, g i D)
      (fun _ => dust b * ∑ i ∈ s, g i 0) :=
  (Law.join h).bound (p.invoice j)

end Crest
end HH
