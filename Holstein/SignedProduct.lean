module

public import Holstein.Finner

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Mark

open MeasureTheory
open scoped ENNReal

variable {V A : Type} [Fintype V] [MeasurableSpace A]
variable {n : ℕ}

omit [Fintype V] in
theorem product_norm (s : Finset V) (f : V → ℂ) : ‖∏ w ∈ s, f w‖ₑ = ∏ w ∈ s, ‖f w‖ₑ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [prod_insert h,prod_insert h,eNorm_mul,ih]

theorem signed_product (μ : Fin n → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    (l r : Fin n → V) (e : ∀ i, l i ≠ r i)
    (f : V → (Fin n → A) → ℂ) (hf : ∀ w, Measurable (f w))
    (d : Incident l r (fun w x => ‖f w x‖ₑ)) (s : (Fin n → A) → ℂ)
    (hs : Measurable s) (hs' : ∀ x, ‖s x‖ₑ ≤ 1)
    (c : V → ℝ≥0∞) (hc : ∀ w, c w < ∞)
    (g : ∀ w, rms (Measure.pi μ) (fun x => ‖f w x‖ₑ) ≤ c w) :
    Integrable (fun x => s x * ∏ w, f w x) (Measure.pi μ) ∧
    ‖∫ x, s x * ∏ w, f w x ∂Measure.pi μ‖ₑ ≤ ∏ w, c w := by
  have b := product_bound μ l r e _ (fun w => (hf w).eNorm) d
  have q : (∫⁻ x, ‖s x * ∏ w, f w x‖ₑ ∂Measure.pi μ) ≤ ∏ w, c w := by
    refine (lintegral_mono ?_).trans (b.trans (prod_le_prod fun w _ => g w))
    intro x
    dsimp only
    rw [eNorm_mul,product_norm]
    exact mul_le_of_le_one_left bot_le (hs' x)
  exact ⟨⟨(hs.mul (univ.measurable_prod fun w _ => hf w)).aestronglyMeasurable,
    q.trans_lt (ENNReal.prod_lt_top fun w _ => hc w)⟩,
    (eNorm_integral_le_lintegral_eNorm _).trans q⟩

end Mark
end HH
