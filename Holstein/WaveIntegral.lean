module

public import Holstein.WaveCollect

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : E → ℝ}
    {A B : E → ℝ≥0∞} {l j o : List E}

def flux (U : E → ℝ) (x : E) := ENNReal.ofReal (exp (-U x))

def over : List E → (E → ℝ≥0∞) → E → ℝ≥0∞
  | [], A => A
  | d::l, A => fun x => ∫⁻ s : ℝ, over l A (x+s • d)

theorem over_cat (l j : List E) (A : E → ℝ≥0∞) :
    over (l++j) A = over l (over j A) := by
  induction l with
  | nil => rfl
  | cons d l ih => rw [List.cons_append,over,ih];rfl

theorem over_flux (p : allowed l U) : over l (flux U) = flux (reduce l U) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    funext x
    have r := p.1 x
    rw [over,ih p.2,reduce,flux]
    rw [Sweep,free,neg_neg,Real.exp_log (Density.size r),mass,
      ofReal_integral_eq_lintegral_ofReal (Density.int r)
        (Eventually.of_forall fun z => (Density.pos r z).le)]
    rfl

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem flux_inj (p : flux U = flux V) : U = V := by
  funext x
  have e := congrArg ENNReal.toReal (congrFun p x)
  simp only [flux,ENNReal.toReal_ofReal (exp_pos _).le,Real.exp_eq_exp,neg_inj] at e
  exact e

theorem over_scale (l : List E) (A : E → ℝ≥0∞) {a : ℝ≥0∞} (n : a ≠ ⊤) :
    over l (fun x => a*A x) = fun x => a*over l A x := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    funext x
    rw [over,ih,over]
    exact lintegral_const_mul' _ _ n

end Wave
end HH
