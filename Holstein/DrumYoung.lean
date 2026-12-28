module

public import Holstein.DrumAmplitude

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

theorem two_exp {X Y Z a c r : ℝ} (e : X+Y-2*Z ≤ c) (p : 0 < r) (v : ℝ) :
    exp (-Z)*v ≤ (exp (-a)/r/2) * (exp (-X)*v^2) + (exp (c+a)*r/2)*exp (-Y) := by
  let A := exp (-a)/r*exp (-X)
  let B := exp (c+a)*r*exp (-Y)
  have h : exp (-Z)^2 ≤ A*B := by
    have eq : A*B = exp (-X)*exp (-Y)*exp c := by
      unfold A B
      rw [Real.exp_add]
      field_simp
      rw [Real.exp_neg a]
      field_simp
    rw [eq,sq,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [e]
  have d : 0 < A := by unfold A; positivity
  suffices exp (-Z)*v ≤ (A*v^2 + B)/2 by
    unfold A B at this
    linarith only [this]
  apply le_of_mul_le_mul_left _ d
  linarith only [sq_nonneg (A*v - exp (-Z)),h]

variable {h : E → ℂ}

theorem Ready.tilt (p : Ready l U) (q : Cap h 1)
    (d : upper U v c) (u : 0 < r)
    (b : RMS (law l U 0) (fun z => h (v+z)) r)
    (z : normZ l U (v+v) ≤ exp (-(c+2*a))*normZ l U 0) :
    ‖amp l U h v‖ ≤ exp (-a)*normZ l U 0*r := by
  have e : Cap (fun z => h (v+z)) 1 := ⟨q.cont.comp (continuous_const.add continuous_id),
    fun _ => q.le _⟩
  obtain ⟨i,j⟩ := p.weighed e.sq 0
  obtain ⟨o,t⟩ := p.integrates (v+v)
  rw [p.amp_unfold q.cont]
  refine (norm_integral_le_of_norm_le
    ((i.const_mul (exp (-a)/r/2)).add (o.const_mul (exp (c+a)*r/2))) ?_).trans ?_
  · refine Eventually.of_forall fun w => ?_
    have s := d (v+w)
    rw [chord,show v+w+v=v+v+w by abel,add_sub_cancel_left,add_comm] at s
    simp only [Pi.add_apply,zero_add,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    exact two_exp s u _
  simp only [Pi.add_apply]
  rw [integral_add (i.const_mul _) (o.const_mul _),integral_const_mul,
    integral_const_mul,j,t]
  have l₁ : avg l U (fun w => ‖h (v+w)‖^2) 0 ≤ r^2 := b.le
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l₁ (normZ_pos ..).le)
      (by positivity : 0 ≤ exp (-a)/r/2))
    (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ exp (c+a)*r/2)))
  have a₁ : exp (c+a) * exp (-(c+2*a)) = exp (-a) := by
    rw [← Real.exp_add];congr 1;ring
  apply le_of_eq
  rw [← a₁]
  field_simp
  ring

end Drum
end HH
