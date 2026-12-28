module

public import Holstein.DeckRatio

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

def fine (k : ℝ) (C : Finset (Sites d L)) (x : Sites d L) :=
  if x ∈ C then ENNReal.ofReal k else 0

def risk (b : ℕ) (k : ℝ) (M C : Finset (Sites d L)) (x : Sites d L) :=
  2*Crest.bill b M x + fine k C x

section
omit [NeZero L]

theorem fine_cover (a : B ⊆ foot C) (τ : ℝ) (D : Glow.Field d L) :
    ENNReal.ofReal (amount τ B D) ≤ weighted D (fine (Arc.strength τ) C) := by
  unfold weighted amount
  rw [ENNReal.ofReal_mul (sq_nonneg τ),ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset (subset_univ B))
  refine sum_le_sum fun i g => ?_
  rw [fine,ite_eq_left (mem_product.mp (a g)).1,mul_comm]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (le_mul_of_one_le_right (sq_nonneg _) (by norm_num [Arc.α]))) bot_le

theorem weight_add (D : Glow.Field d L) (w r : Sites d L → ℝ≥0∞) :
    weighted D (fun x => w x+r x) = weighted D w + weighted D r := by
  simp only [weighted,mul_add,sum_add_distrib]

theorem weight_right (D : Glow.Field d L) (w : Sites d L → ℝ≥0∞) (c : ℝ≥0∞) :
    weighted D (fun x => w x*c) = weighted D w * c := by
  simp only [weighted,sum_mul,mul_assoc]

end

end Deck
end HH
