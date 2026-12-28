module

public import Holstein.DrumVariance
public import Holstein.WaveCoherence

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

def spin (a : ℝ) := Complex.exp (a * Complex.I)

theorem spin_cont : Continuous spin := by unfold spin;fun_prop

@[simp] theorem spin_zero : spin 0 = 1 := by simp [spin]

@[simp] theorem spin_norm (a : ℝ) : ‖spin a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

theorem spin_re (a : ℝ) : (spin a).re = cos a := Complex.exp_ofReal_mul_I_re a

theorem spin_add (a b : ℝ) : spin (a+b) = spin a * spin b := by
  rw [spin,Complex.ofReal_add,add_mul,Complex.exp_add];rfl

theorem spin_neg (a : ℝ) : spin (-a) = conj (spin a) := by
  simp [spin,← Complex.exp_conj]

theorem spin_sub (a b : ℝ) : spin (a-b) = spin a * conj (spin b) := by
  rw [sub_eq_add_neg,spin_add,spin_neg]

theorem spin_dist (a b : ℝ) : ‖spin a - spin b‖^2 = 2*(1-cos (a-b)) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,← spin_sub,spin_re,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,spin_norm,spin_norm]
  ring

theorem spin_step (a b : ℝ) : ‖spin a - spin b‖^2 ≤ (a-b)^2 := by
  rw [spin_dist];linarith only [defect_sq (a-b)]

def signal (v x : E) := spin (inner ℝ v x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem signal_cap (v : E) : Cap (signal v) 1 :=
  ⟨spin_cont.comp (by fun_prop : Continuous fun x : E => inner ℝ v x),
    fun x => (spin_norm _).le⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem signal_add (v x y : E) : signal v (x+y) = signal v x * signal v y := by
  rw [signal,inner_add_right,spin_add];rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem signal_pair (v w x : E) : signal (v+w) x = signal v x * signal w x := by
  rw [signal,inner_add_left,spin_add];rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Cap.twist {h : E → ℂ} (a : Cap h r) (v : E) :
    Cap (fun y => signal v y * h y) r := by
  refine ⟨(signal_cap v).cont.mul a.cont,fun y => ?_⟩
  rw [norm_mul,signal,spin_norm,one_mul];exact a.le _

end Drum
end HH
