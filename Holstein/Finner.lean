module

public import Holstein.Disintegrate

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Mark

open MeasureTheory
open scoped ENNReal

variable {V A : Type} [Fintype V] [MeasurableSpace A]
variable {n : ℕ}

def Incident (l r : Fin n → V) (f : V → (Fin n → A) → ℝ≥0∞) : Prop :=
  ∀ w x y, (∀ i, w = l i ∨ w = r i → x i = y i) → f w x = f w y

omit [Fintype V] in
theorem next_incident {l r : Fin (n+1) → V} {f : V → (Fin (n+1) → A) → ℝ≥0∞}
    (d : Incident l r f) (ν : Measure A) :
    Incident (fun i : Fin n => l i.succ) (fun i => r i.succ)
      (fun w => contract ν (f w)) := by
  intro w x y h
  apply congrArg (rms ν)
  funext a
  refine d _ _ _ ?_
  intro i hi
  cases i using Fin.cases with
  | zero => rw [first,first]
  | succ j => rw [tail,tail]; exact h j hi

theorem head_bound (ν : Measure A) [IsProbabilityMeasure ν]
    {l r : Fin (n+1) → V} (e : l 0 ≠ r 0) {f : V → (Fin (n+1) → A) → ℝ≥0∞}
    (hf : ∀ w, Measurable (f w)) (d : Incident l r f) (y : Fin n → A) :
    (∫⁻ a, ∏ w, f w (insertLabel n (a,y)) ∂ν) ≤ ∏ w, contract ν (f w) y := by
  refine two_end ν _ _ e (fun w a => f w (insertLabel n (a,y))) (fun w => ?_) ?_
  · exact (hf w).comp ((insertLabel n).measurable.comp
      (measurable_id.prodMk measurable_const))
  intro w p q a b
  refine d w _ _ ?_
  intro i hi
  cases i using Fin.cases with
  | zero => exact (hi.elim p q).elim
  | succ j => rw [tail,tail]

/-- A mark may be read at either or both endpoints. Dependencies between the
two endpoints of one edge are retained throughout the elimination. -/
theorem product_bound (μ : Fin n → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    (l r : Fin n → V) (e : ∀ i, l i ≠ r i)
    (f : V → (Fin n → A) → ℝ≥0∞) (hf : ∀ w, Measurable (f w))
    (d : Incident l r f) :
    (∫⁻ x, ∏ w, f w x ∂Measure.pi μ) ≤ ∏ w, rms (Measure.pi μ) (f w) := by
  induction n with
  | zero =>
    let y : Fin 0 → A := Fin.elim0
    have a (w) : f w = fun _ => f w y :=
      funext fun x => congrArg (f w) (Subsingleton.elim x y)
    have b (w) : rms (Measure.pi μ) (f w) = f w y :=
      (congrArg (rms (Measure.pi μ)) (a w)).trans (rms_const ..)
    have c : (fun x => ∏ w, f w x) = fun _ => ∏ w, f w y :=
      funext fun x => prod_congr rfl (fun w _ => congrFun (a w) x)
    change (∫⁻ x, (fun z => ∏ w, f w z) x ∂Measure.pi μ) ≤ _
    rw [c,lintegral_const,measure_univ,mul_one]
    exact le_of_eq (prod_congr rfl (fun w _ => (b w).symm))
  | succ n ih =>
    rw [integrate_head μ (univ.measurable_prod (fun w _ => hf w))]
    refine (lintegral_mono (head_bound (μ 0) (e 0) hf d)).trans ?_
    exact (ih (fun i => μ i.succ) (fun i => l i.succ) (fun i => r i.succ)
      (fun i => e i.succ) (fun w => contract (μ 0) (f w))
      (fun w => contract_meas _ (hf w)) (next_incident d _)).trans_eq
        (prod_congr rfl fun w _ => contract_rms μ (hf w))

end Mark
end HH
