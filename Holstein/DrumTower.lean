module

public import Holstein.DrumContinuous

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

theorem Ready.nonneg (p : Ready l U) (h : ∀ x, 0 ≤ f x) (x) : 0 ≤ avg l U f x := by
  have := p.prob x
  exact integral_nonneg h

theorem Ready.plus (p : Ready l U) (h : Cap f r) (a : ℝ) (x) :
    avg l U (fun y => f y + a) x = avg l U f x + a := by
  have := p.prob x
  simp [avg,integral_add (h.int p x) (integrable_const a)]

theorem Ready.test_of (p : Ready l U) (h : Cap f r) (t : ∀ x, 0 ≤ f x) (x) :
    test l U (fun y => ENNReal.ofReal (f y)) x =
      ENNReal.ofReal (avg l U f x) * flux (reduce l U) x := by
  rw [avg,ofReal_integral_eq_lintegral_ofReal (h.int p x) (Eventually.of_forall t),
    p.mass h.cont.measurable.ennreal_ofReal,flux,mul_comm _ (ENNReal.ofReal (exp (-_))),
    ← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add,neg_add_cancel,
    Real.exp_zero,ENNReal.ofReal_one,one_mul]

theorem Ready.real_of (p : Ready l U) (h : Cap f r) (t : ∀ x, 0 ≤ f x) (x) :
    avg l U f x = exp (reduce l U x) * (test l U (fun y => ENNReal.ofReal (f y)) x).toReal := by
  rw [p.test_of h t,flux,ENNReal.toReal_mul,ENNReal.toReal_ofReal (p.nonneg t x),
    ENNReal.toReal_ofReal (exp_pos _).le,mul_left_comm,← Real.exp_add,add_neg_cancel,
    Real.exp_zero,mul_one]

theorem tower_nn (p : Ready l U) (q : Ready j U) (e : l.Perm (o++j))
    (h : Cap f r) (t : ∀ x, 0 ≤ f x) (x) : avg l U (avg j U f) x = avg l U f x := by
  rw [p.real_of (h.after q) (q.nonneg t),p.real_of h t,
    test_perm (A:=fun y => ENNReal.ofReal (avg j U f y)) e p.cont (ENNReal.continuous_ofReal.comp (h.smooth q)),test_perm (A:=fun y => ENNReal.ofReal (f y)) e p.cont (ENNReal.continuous_ofReal.comp h.cont)]
  have eq : test j U (fun z => ENNReal.ofReal (avg j U f z)) =
      test j U (fun z => ENNReal.ofReal (f z)) := by
    funext z
    rw [q.test_of h t]
    exact test_blind q.good (fun u v b => congrArg ENNReal.ofReal (q.slip b f u))
      (fun _ => ENNReal.ofReal_ne_top) z
  unfold test
  rw [over_cat,over_cat]
  exact congrArg (fun a : E → ℝ≥0∞ => exp (reduce l U x) * (over o a x).toReal) eq

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Cap.plus (a : Cap f r) (b : ℝ) : Cap (fun x => f x + b) (r+‖b‖) :=
  ⟨a.cont.add continuous_const,fun x => (norm_add_le ..).trans (add_le_add_left (a.le x) _)⟩

theorem tower_real (p : Ready l U) (q : Ready j U) (e : l.Perm (o++j))
    (h : Cap f r) (x) : avg l U (avg j U f) x = avg l U f x := by
  have a := tower_nn p q e (h.plus r) (fun y => by
    have t := h.le y
    rw [Real.norm_eq_abs,abs_le] at t
    exact neg_le_iff_add_nonneg.mp t.1) x
  rw [show avg j U (fun y => f y + r) = fun z => avg j U f z + r from
    funext (q.plus h r),p.plus (h.after q),p.plus h] at a
  exact add_right_cancel a

variable {h : E → ℂ}

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Cap.re (a : Cap h r) : Cap (fun y => (h y).re) r :=
  ⟨Complex.continuous_re.comp a.cont,fun y => (Complex.abs_re_le_norm _).trans (a.le y)⟩

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Cap.im (a : Cap h r) : Cap (fun y => (h y).im) r :=
  ⟨Complex.continuous_im.comp a.cont,fun y => (Complex.abs_im_le_norm _).trans (a.le y)⟩

theorem Cap.read_re (a : Cap h r) (p : Ready l U) (x) :
    (avg l U h x).re = avg l U (fun y => (h y).re) x :=
  (integral_re (a.int p x)).symm

theorem Cap.read_im (a : Cap h r) (p : Ready l U) (x) :
    (avg l U h x).im = avg l U (fun y => (h y).im) x :=
  (integral_im (a.int p x)).symm

theorem tower (p : Ready l U) (q : Ready j U) (e : l.Perm (o++j))
    (a : Cap h r) (x) : avg l U (avg j U h) x = avg l U h x := by
  apply Complex.ext
  · rw [(a.after q).read_re p,a.read_re p,funext (a.read_re q),tower_real p q e a.re]
  rw [(a.after q).read_im p,a.read_im p,funext (a.read_im q),tower_real p q e a.im]

end Drum
end HH
