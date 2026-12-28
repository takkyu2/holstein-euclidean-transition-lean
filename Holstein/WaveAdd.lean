module

public import Holstein.WaveTest

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {j o : List E} {A B : E → ℝ≥0∞}

variable {ι : Type} {H : ι → E → ℝ≥0∞}

omit [FiniteDimensional ℝ E] in
theorem over_sum [MeasurableSpace E] [BorelSpace E] (l : List E)
    (s : Finset ι) (p : ∀ i ∈ s, Measurable (H i)) :
    over l (fun x => ∑ i ∈ s, H i x) = fun x => ∑ i ∈ s, over l (H i) x := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    funext x
    simp only [over,ih]
    exact lintegral_finsetSum _ fun i e =>
      ((measured l (p i e)).comp
        (show Continuous (fun t : ℝ => x+t • d) by fun_prop).measurable)

variable [Fintype ι] [Nonempty ι] {F : ι → E → ℝ}

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
theorem flux_unite (F : ι → E → ℝ) (x : E) :
    flux (unite F) x = ∑ i, flux (F i) x := by
  rw [flux,unite,neg_neg,Real.exp_log (total_pos ..),total,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => (exp_pos _).le)]
  rfl

omit [FiniteDimensional ℝ E] in
theorem test_unite (l : List E) (p : ∀ i, Continuous (F i)) (s : Continuous A) :
    test l (unite F) A = fun x => ∑ i, test l (F i) A x := by
  let _ := borel E
  have : BorelSpace E := ⟨rfl⟩
  simp only [test,flux_unite,mul_sum]
  exact over_sum (H:=fun i x => A x * flux (F i) x) l univ fun i _ => plain_meas (p i) s

end Wave
end HH
