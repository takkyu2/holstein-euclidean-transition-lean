module

public import Holstein.WaveWeight

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {j o : List E} {A B : E → ℝ≥0∞}

theorem over_mono (l : List E) (u : ∀ x, A x ≤ B x) (x : E) :
    over l A x ≤ over l B x := by
  induction l generalizing x with
  | nil => exact u _
  | cons d l ih =>
    simp only [over]
    exact lintegral_mono fun _ => ih _

theorem test_mono (l : List E) (U : E → ℝ) (u : ∀ x, A x ≤ B x) (x : E) :
    test l U A x ≤ test l U B x :=
  over_mono _ (fun _ => mul_le_mul_of_nonneg_right (u _) bot_le) _

theorem test_const (l : List E) (U : E → ℝ) (x : E) :
    test l U 1 x = over l (flux U) x := by simp [test]

theorem over_add (l : List E) (s : Continuous A) :
    over l (fun x => A x + B x) = fun x => over l A x + over l B x := by
  let _ := borel E
  have : BorelSpace E := ⟨rfl⟩
  induction l with
  | nil => rfl
  | cons d l ih =>
    funext x
    simp only [over,ih]
    exact lintegral_add_left ((measured _ s.measurable).comp
      (show Continuous (fun t : ℝ => x+t • d) by fun_prop).measurable) _

omit [InnerProductSpace ℝ E]

theorem flux_cont (t : Continuous U) : Continuous (flux U) :=
  ENNReal.continuous_ofReal.comp t.neg.rexp

theorem flux_mul_cont {a : ℝ≥0∞} (e : a ≠ ⊤) (t : Continuous U) :
    Continuous (fun x => a*flux U x) :=
  continuous_const.ennreal_mul (flux_cont t) (fun _ => Or.inr ENNReal.ofReal_ne_top)
    (fun _ => Or.inr e)

end Wave
end HH
