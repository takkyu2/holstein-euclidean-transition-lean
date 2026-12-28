module

public import Holstein.ArcEnvelope

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

def pad (y : ℝ) := cover (y^2)
def base (y : ℝ) := exp (-2*y^2)*(1/2000)
def amp (τ x y : ℝ) := fac (τ^2) x (y/τ)
def total (τ x : ℝ) := mass (amp τ x)

theorem pad_int : Integrable pad := by
  have j : pad = fun y : ℝ => 1000000000 * exp (-(1/4000)*y^2) := by
    ext; unfold pad cover; ring_nf
  rw [j]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4000)).const_mul _

theorem base_den : Density base :=
  ⟨fun x => by unfold base; positivity,by unfold base;fun_prop,
    (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<2)).mul_const _⟩

theorem cancel (ht : 0 < τ) (y : ℝ) : τ^2*(y/τ)^2 = y^2 := by
  rw [← mul_pow,mul_div_cancel₀ _ ht.ne']

theorem amp_den (ht : 0 < τ) (x : ℝ) : Density (amp τ x) := by
  have h : Continuous (amp τ x) := by unfold amp fac gap excess rate cost;fun_prop
  refine ⟨fun y => mul_pos (exp_pos _) (lt_of_lt_of_le (by norm_num) (rate_bound _).1),
    h,pad_int.mono' h.aestronglyMeasurable (Eventually.of_forall fun y => ?_)⟩
  rw [Real.norm_eq_abs]
  have e := fac_bound (sq_nonneg τ) x (y/τ)
  rw [cancel ht] at e
  exact e

theorem base_le (ht : 0 < τ) (x : ℝ) : mass base ≤ total τ x := by
  apply integral_mono base_den.int (amp_den ht x).int
  intro y
  have e := fac_floor (sq_nonneg τ) x (y/τ)
  rw [cancel ht] at e
  exact e

theorem amp_pos (ht : 0 < τ) (x : ℝ) : 0 < total τ x :=
  base_den.size.trans_le (base_le ht x)

theorem weigh (p : Integrable f) (w : ∀ y, |f y| ≤ pad y*z) :
    |mass f| ≤ mass pad*z := by
  unfold mass
  rw [← Real.norm_eq_abs,← integral_mul_const]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono p.norm (pad_int.mul_const z) fun y => by rw [Real.norm_eq_abs];apply w)

end Arc
end HH
