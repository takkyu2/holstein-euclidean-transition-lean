module

public import Holstein.DrumTip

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

variable {h i : E → ℂ}

def normZ (l : List E) (U : E → ℝ) (x : E) := exp (-reduce l U x)

def amp (l : List E) (U : E → ℝ) (h : E → ℂ) (x : E) :=
  (normZ l U x:ℂ) * avg l U h x

def dipLoss (h : E → ℂ) (x : E) := ENNReal.ofReal (1-(h x).re)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem normZ_pos (l : List E) (U : E → ℝ) (x) : 0 < normZ l U x := exp_pos _

theorem Ready.amp_norm (p : Ready l U) (a : Cap h r) (x) :
    ‖amp l U h x‖ ≤ normZ l U x * r := by
  rw [amp,norm_mul,Complex.norm_real,Real.norm_of_nonneg (normZ_pos ..).le]
  exact mul_le_mul_of_nonneg_left (a.norm p x) (normZ_pos ..).le

theorem Ready.amp_slip (p : Ready l U) (q : v ∈ space l) (h : E → ℂ) (x) :
    amp l U h (x+v) = amp l U h x := by rw [amp,p.slip q,normZ,slides _ q];rfl

theorem Ready.amp_unfold (p : Ready l U) (a : Continuous h) (x) :
    amp l U h x = ∫ z, (exp (-U (x+z)):ℂ)*h (x+z) ∂plane l := by
  rw [amp,p.expand a,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Complex.real_smul,normZ,pdf,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,
    show -reduce l U x+(reduce l U x-U (x+z)) = -U (x+z) by ring]

theorem Ready.weighed (p : Ready l U) (a : Cap f r) (x) :
    Integrable (fun z => exp (-U (x+z))*f (x+z)) (plane l) ∧
    ∫ z, exp (-U (x+z))*f (x+z) ∂plane l = normZ l U x * avg l U f x := by
  have i : (fun z => exp (-U (x+z))*f (x+z)) =
      fun z => normZ l U x * (pdf l U x (x+z) • f (x+z)) := by
    funext z
    rw [normZ,pdf,smul_eq_mul,← mul_assoc,← Real.exp_add,
      show -reduce l U x + (reduce l U x-U (x+z)) = -U (x+z) by ring]
  rw [i]
  exact ⟨(a.weigh p x).const_mul _,by rw [integral_const_mul,p.expand a.cont]⟩

theorem Ready.integrates (p : Ready l U) (x) :
    Integrable (fun z => exp (-U (x+z))) (plane l) ∧
    ∫ z, exp (-U (x+z)) ∂plane l = normZ l U x := by
  have := p.prob x
  simpa [avg] using p.weighed (f:=fun _ => 1) (r:=1)
    ⟨continuous_const,fun _ => norm_one.le⟩ x

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem Cap.loss_nn (a : Cap h 1) (x) : 0 ≤ 1 - (h x).re :=
  sub_nonneg.mpr ((le_abs_self _).trans (a.re.le x))

theorem Ready.loss_eq (p : Ready l U) (a : Cap h 1) (x) :
    test l U (dipLoss h) x = ENNReal.ofReal (normZ l U x - (amp l U h x).re) := by
  have := p.prob x
  have w : Cap (fun y => 1 - (h y).re) 2 := by
    refine ⟨continuous_const.sub a.re.cont,fun y => ?_⟩
    rw [Real.norm_of_nonneg (a.loss_nn _)]
    have t := (abs_le.mp (Complex.abs_re_le_norm (h y))).1
    linarith only [t,a.le y]
  have q : avg l U (fun y => 1 - (h y).re) x = 1 - (avg l U h x).re := by
    rw [a.read_re p,avg,integral_sub (integrable_const _) (a.re.int p x),avg]
    simp
  unfold dipLoss
  rw [p.test_of w a.loss_nn,q,flux,← ENNReal.ofReal_mul'
    (exp_pos _).le,amp,Complex.re_ofReal_mul,normZ]
  congr 1;ring

end Drum
end HH
