module

public import Holstein.MeltAverage
public import Holstein.MeltChoice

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

theorem circle_fin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {α : Type} (s : Finset α) (l : List E)
    {H : α → E → ℝ≥0∞} (m : ∀ i, Measurable (H i)) (x : E) :
    circle l (fun z => ∑ i ∈ s, H i z) x = ∑ i ∈ s, circle l (H i) x := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    simp only [circle,ih]
    exact lintegral_finsetSum s fun i _ => ((circle_meas l (m i)).comp
      (show Continuous (fun t : ℝ => x+t • v) by fun_prop).measurable)

def thermal (τ : ℝ) (R : Glow.Field d L → ℝ) (I : Finset (Roads d L))
    (O : Glow.Field d L → ℝ≥0∞) (D : Glow.Field d L) :=
  circle (axes d L) (fun F => readings R O F * chargeAt τ I F) D

def pieces (τ : ℝ) (R : Glow.Field d L → ℝ) (I : Finset (Roads d L))
    (C : Finset (Sites d L)) (O : Glow.Field d L → ℝ≥0∞) (D : Glow.Field d L) :=
  ∑ T ∈ Iᶜ.powerset, Sea.average (sliceAt τ R (optionAt I T C) O D)

omit [NeZero L] in
theorem charge_meas (τ : ℝ) (I : Finset (Roads d L)) : Measurable (chargeAt τ I) := by
  unfold chargeAt Rail.pos Arc.cost
  exact Finset.measurable_prod _ fun i _ => by fun_prop

theorem collect (h : 0 < τ) (a : cyclic R) (c : Continuous R)
    (e : Continuous O) (u : periodic O) (I : Finset (Roads d L))
    (C : Finset (Sites d L)) (D : Glow.Field d L) :
    pieces τ R I C O D =
      circle (axes d L) (fun F =>
        readings R O F * ∑ T ∈ Iᶜ.powerset, blend τ (optionAt I T C) F) D := by
  unfold pieces
  simp_rw [integrate h a c e u,mul_sum]
  exact (circle_fin _ _ (H:=fun T F => readings R O F * blend τ (optionAt I T C) F)
    (fun _ => (readings_meas c e).mul (blend_meas h _)) D).symm

end Melt
end HH
