module

public import Holstein.BoughMajor
public import Holstein.BoughMixed

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Bough

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard Period
variable {ρ₀ : Option Bool} {d L : ℕ} [NeZero L] (v : d ≤ 3) (h : 3 ≤ L) (e : 600 ≤ L)
    (S : Trial ρ₀) (a : 2 ≤ d) (t : 0 < S.t)
    (z : Period.Sites d L → Sew.Tag) {ε : ℝ} (u : Accurate S ε)
    (m : Within (radius S.D) z) (l : ∀ i, (z i).angle = 0)


include v h e a t u m l
theorem strip_weight (A : Finset (Sites d L)) (q : Roads d L → ℂ) (b : ∀ i, |(q i).im| ≤ 1/2)
    (σ : Fin 6) (f : ∀ i, Seam.near σ i.1 → (q i).im = 0) :
    ‖bare (streets d L) A S z q‖ ≤ major S.D ^ A.card := by
  rw [bare,due,norm_mul,major,mul_pow,← pow_mul]
  refine mul_le_mul (strip v h e S a t z u m l A q b σ f) ?_ (norm_nonneg _)
    (pow_nonneg (zero_le_one.trans (bg_ge _)) _)
  refine (Finset.norm_prod_le ..).trans ?_
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => toll_strip _ z q S.D i (b i))).trans ?_
  rw [prod_const]
  exact pow_le_pow_right₀ (wall_one _) (touch_size v A)

theorem broad (C : Finset (Sites d L)) (q : Roads d L → ℂ) (b : ∀ i, |(q i).im| ≤ 1/2)
    (σ : Fin 6) (f : ∀ i, Seam.near σ i.1 → (q i).im = 0) :
    ‖mob (fun A => bare (streets d L) A S z q) C‖ ≤ (2*major S.D)^C.card := by
  rw [mul_pow]
  exact Fold.count_mob _ (fun A y => (strip_weight v h e S a t z u m l A q b σ f).trans
    (pow_le_pow_right₀ (major_one _) (card_le_card y)))

end Bough
end HH
