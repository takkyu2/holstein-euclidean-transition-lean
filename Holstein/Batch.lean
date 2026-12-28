module

public import Holstein.ErrorRV

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace T5

open Matrix Heat Flow Word Macro Transport EndTrace Moment Phase

open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω]
variable {m k : ℕ} {h c b R : ℝ}
variable {z : Tape k} {a : Color}
variable {H x y r l : ℝ} {s : Cell.Spin} {f ℓ h₀ : ℕ → ℝ} {ρ : Color → ℝ}
variable {σ : Kinds k}
variable {Z : Ω → Tape k}

structure Batch (k : ℕ) where
  Space : Type
  [measurable : MeasurableSpace Space]
  law : Measure Space
  probability : IsProbabilityMeasure law
  seq : Space → Tape k
  kinds : Space → Kinds k
  random : Random seq
  tags : Measurable kinds
  allowed : ∀ᵐ i ∂law, Fits (seq i) ∧ 0 ≤ adjust (seq i)

attribute [instance] Batch.measurable Batch.probability

def lossHH (T : Batch k) (m : ℕ) (t c h x y : ℝ) (s : Cell.Spin) (ρ : Color → ℝ) (a : Color)
    (i : T.Space) := Error m t c h x y s ρ a (T.kinds i) (T.seq i)
def lossSpin (T : Batch k) (m : ℕ) (c h x y : ℝ) (s : Cell.Spin) (ρ : Color → ℝ) (a : Color)
    (i : T.Space) := Middle m c h x y s ρ a (T.kinds i) (T.seq i)
def costHH (T : Batch k) (m : ℕ) (t c h x y : ℝ) (s : Cell.Spin) (ρ : Color → ℝ) (a : Color) :=
  ∫ i, lossHH T m t c h x y s ρ a i ∂T.law
def costSpin (T : Batch k) (m : ℕ) (c h x y : ℝ) (s : Cell.Spin) (ρ : Color → ℝ) (a : Color) :=
  ∫ i, lossSpin T m c h x y s ρ a i ∂T.law

theorem measurable_HH (T : Batch k) [NeZero m] (t c h x y : ℝ) (s : Cell.Spin)
    (ρ : Color → ℝ) (a : Color) :
    AEStronglyMeasurable (lossHH T m t c h x y s ρ a) T.law :=
  (T.random.error_rv t c h x y s ρ a T.tags).aestronglyMeasurable

theorem measurable_spin (T : Batch k) [NeZero m] (hc : 0 < c) (h x y : ℝ) (s : Cell.Spin)
    (ρ : Color → ℝ) (a : Color) :
    AEStronglyMeasurable (lossSpin T m c h x y s ρ a) T.law :=
  (T.random.middle_rv hc h x y s ρ a T.tags T.allowed).aestronglyMeasurable

theorem bound_integral {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ} {A : ℝ}
    (u : AEStronglyMeasurable g μ) (b : ∀ᵐ i ∂μ, ‖g i‖ ≤ A) :
    Integrable g μ ∧ ‖∫ i, g i ∂μ‖ ≤ A := by
  refine ⟨(integrable_const A).mono' u b,?_⟩
  have e := norm_integral_le_of_norm_le (integrable_const A) b
  simpa only [integral_const,probReal_univ,one_smul] using e

end T5
end HH
