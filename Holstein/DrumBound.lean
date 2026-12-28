module

public import Holstein.DrumLast

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Period Z8 Glow Globe
variable {L r R n m : ℕ} [NeZero L] {a x y z v w : Sites 2 L} {i : Fin 2}
    {A B : Finset (Roads 2 L)} {F G D : Glow.Field 2 L} {f g : Sites 2 L → ℝ}
    {l j o : List (Sites 2 L)} {X Y : Finset (Sites 2 L)}
    {U V : Glow.Field 2 L → ℝ} {h : Glow.Field 2 L → ℂ} {k t s : ℝ}
open Grove
variable {p : List (Token 2 L)} {b : ℕ} {α γ : Token 2 L} {S : Finset (Finset (Roads 2 L))}
open Wave
variable {Q : Glow.Field 2 L → ℝ} {H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ}

variable {δ C J K Z : Glow.Field 2 L} {I : Submodule ℝ (Glow.Field 2 L)} {u m₁ w₁ : ℝ}
variable {Φ : Token 2 L → Glow.Field 2 L} {p₀ : List (Token 2 L)}
    {T : Finset (Finset (Roads 2 L))} {W : Glow.Field 2 L → ℝ}
    {q : Loop.Tile 2 L ℤ} {s₀ : Flip.Sample 2 L}
    {V₀ : Finset (Sites 2 L) → Glow.Field 2 L → ℝ}
def Bound (a : Glow.Field 2 L → ℝ≥0∞) (Z : ℝ≥0∞) (w : Sites 2 L → ℝ≥0∞) :=
  ∀ x y, ∑ z, a (pitch 0 (x+z) (y+z)) ≤
    volume2 L * (allowance2 (sep x y)*Z + charge (sep x y)*w x)

theorem lifted_bound (r₀ : Flip.Scene b k X G U V₀) (e : cold k) :
    Bound (fun D => Flip.bare k U G (Wave.defect D) 0) (Flip.bare k U G 1 0)
      (Flip.reward b k X G V₀) := by
  intro x y
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (r₀.fine x) bot_le) _) bot_le)
  unfold Flip.bare
  rw [← Flip.swap,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← tsum_add,
    ← ENNReal.tsum_mul_left]
  refine Flip.each r₀.par X id (fun _ _ i => i) ?_ ?_
  · intro s h
    simp only [Flip.atom_zero h,sum_const_zero]
    exact bot_le
  intro t g p Y f
  obtain ⟨l,s,rfl⟩ := r₀.family f g
  simp only [id_eq,Flip.orbit_sum,Flip.orbit_mul,Flip.orbit_add]
  exact sign_sum r₀ s e x y

variable {a₀ : Glow.Field 2 L → ℝ≥0∞} {Z₀ c : ℝ≥0∞}
    {w₀ w' : Sites 2 L → ℝ≥0∞} {α₀ : Type} {s₁ : Finset α₀}
    {f₀ : α₀ → Glow.Field 2 L → ℝ≥0∞} {g₀ : α₀ → ℝ≥0∞}
    {u₀ : α₀ → Sites 2 L → ℝ≥0∞}

theorem Bound.grow (p : Bound a₀ Z₀ w₀) (t : ∀ x, w₀ x ≤ w' x) : Bound a₀ Z₀ w' :=
  fun x y => (p x y).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (t x) bot_le) _) bot_le)

theorem Bound.scale (p : Bound a₀ Z₀ w₀) (c : ℝ≥0∞) :
    Bound (fun D => c*a₀ D) (c*Z₀) (fun x => c*w₀ x) := by
  intro x y
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (p x y) bot_le).trans_eq ?_
  rw [mul_left_comm c,mul_add,mul_left_comm c (allowance2 _),mul_left_comm c (charge _)]

theorem Bound.join (p : ∀ i ∈ s₁, Bound (f₀ i) (g₀ i) (u₀ i)) :
    Bound (fun D => ∑ i ∈ s₁, f₀ i D) (∑ i ∈ s₁, g₀ i) (fun x => ∑ i ∈ s₁, u₀ i x) := by
  intro x y
  rw [sum_comm]
  refine (sum_le_sum fun i t => p i t x y).trans_eq ?_
  simp only [← mul_sum,sum_add_distrib]

theorem Bound.cancel (h : c ≠ 0) (t : c ≠ ⊤)
    (p : Bound (fun F => c*a₀ F) (c*Z₀) (fun x => c*w₀ x)) :
    Bound a₀ Z₀ w₀ := by
  simpa only [← mul_assoc,ENNReal.inv_mul_cancel h t,one_mul] using p.scale c⁻¹

end Drum
end HH
