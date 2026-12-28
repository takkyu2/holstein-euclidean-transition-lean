module

public import Holstein.BoughTwig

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


include v h e a t u m l in
theorem strip (A : Finset (Sites d L)) (q : Roads d L → ℂ) (b : ∀ i, |(q i).im| ≤ 1/2)
    (σ : Fin 6) (f : ∀ i, Seam.near σ i.1 → (q i).im = 0) :
    ‖draw (streets d L) A (touch (streets d L) A) S z q‖ ≤
      Shard.background S.D ^ A.card := by
  let g := streets d L
  let Y := touch g A
  have p : Seam.Pick v σ false (∅ : Finset (Sites d L)) := by
    constructor <;> simp [Fold.Spaced]
  let M := cut v e p A
  have H : M.Good ∅ := Shard.good v e p a (empty_subset _)
  let P := Seam.potential (fun i => (q i).re) σ
  let y := pose P z
  let Q := fun i => q i - ↑(P (g i).1 - P (g i).2)
  have a₀ : Within (radius S.D) y := shell S z P m l
  have b₀ (i) : |(Q i).im| ≤ 1/2 := by simpa [Q] using b i
  have J : M.Outside Q := by
    intro i r
    rcases internal σ false ∅ i r with w|w
    · simp [mem_touch] at w
    have j : P (g i).1 - P (g i).2 = (q i).re :=
      Seam.gradient (x:=i.1) (i:=i.2) (fun i => (q i).re) v e w
    have u₀ := f i (Seam.endpoints (x:=i.1) (i:=i.2) e w).1
    simp only [Q,j,sub_eq_zero]
    exact Complex.ext (by simp) (by simp [u₀])
  have k₀ : draw g A Y S z q = draw g A Y S y Q := by
    rw [rotate g A Y S z Q P q (by intro i _;simp [Q])]
    exact wrap ..
  rw [k₀]
  have y₀ : ‖(1:ℂ)‖ ≤ limit S.D ^ (2*M.Y.card) := by
    rw [norm_one]
    exact one_le_pow₀ (ge_one _)
  let W := draw g A Y S y Q
  have k := M.stacked A S y u (street_neat d h) a₀ H t (touch_size v A) Q b₀
    J 1 y₀ (fun _ _ => 1) (by simp) (fun _ => W)
    (fun T r => by rw [subset_empty.mp r];simp; rfl)
    (show (0:ℝ) ≤ 1 by norm_num) (by simp)
  simpa only [mob_empty,card_empty,pow_zero,mul_one] using k

end Bough
end HH
