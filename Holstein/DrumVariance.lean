module

public import Holstein.DrumSeries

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

def Delta (l : List E) (U f g : E → ℝ) := ∀ y, ∀ v ∈ space l, ∀ t : ℝ,
  t*(f (y+v) - f (y-v)) ≤ chord U y v + t^2/10*(g (y+v) + g (y-v))

theorem spread (p : Ready l U) (e : Elastic U k R) (d : 0 ≤ R) (a : Cap f r)
    (b : Cap g s) (w : ∀ y, 0 ≤ g y) (z : avg l U f x = 0) (h : Delta l U f g) :
    avg l U (fun y => (f y)^2) x ≤ 3/10*avg l U g x := by
  have j := a.nn
  let t := 1/100/(r+1)
  have u : 0 < t := by unfold t;positivity
  have m : |t| * r ≤ 1/100 := by
    rw [abs_of_pos u]
    exact (mul_le_mul_of_nonneg_left (show r ≤ r+1 by linarith) u.le).trans
      (le_of_eq (div_mul_cancel₀ _ (by positivity : r+1 ≠ 0)))
  have q := product p e d (seed_cap a b t) (seed_cap a b (-t)) (fun y v i => by
    unfold seed;linarith only [h y v i t]) x
  have c := rise p a b w z m
  have o := rise p a b w z (t:=-t) (by rw [abs_neg];exact m)
  rw [neg_sq] at o
  by_contra! i
  have y := mul_lt_mul_of_pos_left i (sq_pos_of_pos u)
  have f1 : 1 < avg l U (fun y => exp (seed f g t y)) x := by linarith only [c,y]
  have f2 : 1 < avg l U (fun y => exp (seed f g (-t) y)) x := by linarith only [o,y]
  exact (not_lt.mpr q) (one_lt_mul_of_lt_of_le f1 f2.le)

theorem variance (p : Ready l U) (e : Elastic U k R) (d : 0 ≤ R) (a : Cap f r)
    (b : Cap g s) (w : ∀ y, 0 ≤ g y) (h : Delta l U f g) (x) :
    avg l U (fun y => (f y - avg l U f x)^2) x ≤ 3/10*avg l U g x := by
  simp only [sub_eq_add_neg]
  refine spread p e d (a.plus _) b w ?_ ?_
  · rw [p.plus a,add_neg_cancel]
  intro y v i t
  rw [add_sub_add_right_eq_sub]
  exact h y v i t

variable {F : E → ℂ}

def Fluct (l : List E) (U : E → ℝ) (F : E → ℂ) (x : E) :=
  avg l U (fun y => ‖F y - avg l U F x‖^2) x

def Swing (l : List E) (U : E → ℝ) (F : E → ℂ) (g : E → ℝ) :=
  ∀ y, ∀ v ∈ space l, ∀ t : ℝ, |t| * ‖F (y+v) - F (y-v)‖ ≤
    chord U y v + t^2/10*(g (y+v) + g (y-v))

theorem fluct_bound (p : Ready l U) (e : Elastic U k R) (d : 0 ≤ R) (a : Cap F r)
    (b : Cap g s) (w : ∀ y, 0 ≤ g y) (h : Swing l U F g) (x) :
    Fluct l U F x ≤ 3/5 * avg l U g x := by
  have c := variance p e d a.re b w (fun y v i t => le_trans (le_abs_self _) (by
    rw [abs_mul,← Complex.sub_re]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg t)).trans
      (h y v i t))) x
  have o := variance p e d a.im b w (fun y v i t => le_trans (le_abs_self _) (by
    rw [abs_mul,← Complex.sub_im]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg t)).trans
      (h y v i t))) x
  rw [← a.read_re p] at c
  rw [← a.read_im p] at o
  have eq (y : E) : ‖F y - avg l U F x‖^2 =
      ((F y).re - (avg l U F x).re)^2 + ((F y).im - (avg l U F x).im)^2 := by
    rw [← Complex.sub_re,← Complex.sub_im,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  have i := (a.re.plus (-(avg l U F x).re)).power.int p x
  have j := (a.im.plus (-(avg l U F x).im)).power.int p x
  simp only [← sub_eq_add_neg] at i j
  unfold Fluct avg
  unfold avg at eq i j
  simp_rw [eq]
  rw [integral_add i j]
  unfold avg at c o
  linarith only [c,o]

end Drum
end HH
