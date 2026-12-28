module

public import Holstein.DrumStir

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Wave
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {l j o : List E} {x y u v w : E} {a b c r s t k m R : ℝ}
    {U V W f g : E → ℝ} {P Q : E → ℝ≥0∞} {I J H : Submodule ℝ E}

variable {T : Bool → E → ℝ} {O : Bool → E → ℂ} {h : E → ℂ} {D : E}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem stir_re (l : List E) (T : Bool → E → ℝ) (O : Bool → E → ℂ) (x) :
    amount l T x * (stir l T O x).re = ∑ b, (amp l (T b) (O b) x).re := by
  rw [stir,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [amp,Complex.re_ofReal_mul,Complex.re_ofReal_mul,share,← mul_assoc,
    mul_div_cancel₀ _ (amount_pos ..).ne']

theorem stir_eq (p : ∀ b, Ready l (T b)) (q : ∀ b, Cap (O b) 1) (x) :
    ∑ b, test l (T b) (dipLoss (stir l T O)) x = ∑ b, test l (T b) (dipLoss (O b)) x := by
  have c := stir_cap p q
  have z (b) : avg l (T b) (stir l T O) x = stir l T O x := by
    refine ((p b).local_eq c.cont continuous_const (i:=fun _ => stir l T O x)
      (fun _ g => stir_slide p O g _)).trans ((p b).const ..)
  have a (b) (f : E → ℂ) (h : Cap f 1) :
      0 ≤ normZ l (T b) x - (amp l (T b) f x).re := by
    apply sub_nonneg.mpr
    simpa using (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ((p b).amp_norm h x))
  simp only [fun b => (p b).loss_eq c x,fun b => (p b).loss_eq (q b) x]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => a b _ c),
    ← ENNReal.ofReal_sum_of_nonneg (fun b _ => a b _ (q b)),sum_sub_distrib,
    sum_sub_distrib,← stir_re l T O x]
  simp only [amp,z,Complex.re_ofReal_mul,← sum_mul,amount]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem loss_times (q : Continuous h) (f : Continuous P) (u : ∀ x, P x ≠ ⊤) :
    Continuous (fun y => dipLoss h y * P y) :=
  (ENNReal.continuous_ofReal.comp (continuous_const.sub (Complex.continuous_re.comp q))).ennreal_mul
    f (fun _ => Or.inr (u _)) (fun _ => Or.inr ENNReal.ofReal_ne_top)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem test_weight (l : List E) (U : E → ℝ) (h : E → ℂ) (f : Blind (space l) P)
    (u : ∀ x, P x ≠ ⊤) (x) :
    test l U (fun y => dipLoss h y*P y) x = P x * test l U (dipLoss h) x := by
  refine over_factor (u x) fun z a => ?_
  simp only [f _ _ a];ac_rfl

omit [FiniteDimensional ℝ E] in
theorem total_pair (p : ∀ b, Ready l (T b)) (q : ∀ b, Continuous (O b))
    (e : j.Perm (o++l)) (f : Blind (space l) P) (v : Continuous P) (u : ∀ x, P x ≠ ⊤) (x) :
    ∑ b, test j (T b) (fun y => dipLoss (O b) y * P y) x =
      over o (fun y => P y * ∑ b, test l (T b) (dipLoss (O b)) y) x := by
  have t (b) := loss_times (q b) v u
  have r (b) : Measurable (test l (T b) (fun y => dipLoss (O b) y * P y)) :=
    measured _ (plain_meas (p b).cont (t b))
  have w (b) : test j (T b) (fun y => dipLoss (O b) y * P y) =
      over o (test l (T b) (fun y => dipLoss (O b) y * P y)) := by
    rw [test_perm e (p b).cont (t b),test,over_cat];rfl
  simp only [w]
  rw [← congrFun (over_sum (H:=fun b => test l (T b)
    (fun y => dipLoss (O b) y * P y)) o univ (fun b _ => r b)) x]
  simp only [test_weight _ _ _ f u,← mul_sum]

theorem stir_test (p : ∀ b, Ready l (T b)) (q : ∀ b, Cap (O b) 1)
    (e : j.Perm (o++l)) (f : Blind (space l) P) (v : Continuous P) (u : ∀ x, P x ≠ ⊤) (x) :
    ∑ b, test j (T b) (fun y => dipLoss (stir l T O) y * P y) x =
    ∑ b, test j (T b) (fun y => dipLoss (O b) y * P y) x := by
  rw [total_pair p (O:=fun _ => stir l T O) (fun _ => (stir_cap p q).cont) e f v u,
    total_pair p (fun b => (q b).cont) e f v u]
  simp only [stir_eq p q]

end Drum
end HH
