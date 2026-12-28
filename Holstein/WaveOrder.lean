module

public import Holstein.WaveIntegral

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : E → ℝ}
    {A B : E → ℝ≥0∞} {l j o : List E}

variable [MeasurableSpace E] [BorelSpace E]

theorem measured (l : List E) (p : Measurable A) : Measurable (over l A) := by
  induction l with
  | nil => exact p
  | cons d l ih =>
    rw [over]
    have w := ih.comp (show Continuous (fun t : E × ℝ => t.1 + t.2 • d) by fun_prop).measurable
    exact w.lintegral_prod_right' (ν:=volume)

theorem over_perm (h : l.Perm j) (p : Measurable A) : over l A = over j A := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [over,over,ih]
  | trans _ _ ih ij => exact ih.trans ij
  | swap a b l =>
    funext x
    have t : Measurable (Function.uncurry
        (fun s r : ℝ => over l A (x+s • b + r • a))) :=
      (measured l p).comp (show Continuous
        (fun u : ℝ × ℝ => x + u.1 • b + u.2 • a) by fun_prop).measurable
    simp only [over]
    rw [lintegral_lintegral_swap t.aemeasurable]
    simp only [add_right_comm x (_ • b)]

omit [MeasurableSpace E] [BorelSpace E] in
theorem reduce_perm (h : l.Perm j) (c : Continuous U) (p : allowed l U) (q : allowed j U) :
    reduce l U = reduce j U := by
  let _ := borel E
  have : BorelSpace E := ⟨rfl⟩
  apply flux_inj
  rw [← over_flux p,← over_flux q]
  exact over_perm h (c.neg.rexp.measurable.ennreal_ofReal)

end Wave
end HH
