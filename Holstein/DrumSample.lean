module

public import Holstein.DrumMirror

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

variable {ι : Type} [Fintype ι] [Nonempty ι] {T : ι → E → ℂ}

def sample (T : ι → E → ℂ) (y : E) := (Fintype.card ι : ℂ)⁻¹ * ∑ i, T i y

section
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E]

theorem sample_cap (h : ∀ i, Cap (T i) r) : Cap (sample T) r := by
  refine ⟨continuous_const.mul (continuous_finsetSum _ fun i _ => (h i).cont),fun y => ?_⟩
  rw [sample,norm_mul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun i _ => (h i).le y)) (by positivity : 0 ≤ (Fintype.card ι : ℝ)⁻¹)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

omit [Nonempty ι] in
theorem sample_mirror (h : ∀ i, Mirror (T i)) : Mirror (sample T) := by
  intro y
  simp only [sample,map_mul,map_inv₀,map_natCast,map_sum,fun i => h i y]

omit [Nonempty ι] [NormedAddCommGroup E] in
theorem sample_mul (z : E → ℂ) (T : ι → E → ℂ) (x) :
    z x * sample T x = sample (fun i y => z y*T i y) x := by
  simp only [sample,mul_left_comm (z x),mul_sum]

end

omit [Nonempty ι] in
theorem sample_avg (p : Ready l U) (h : ∀ i, Cap (T i) r) :
    avg l U (sample T) = sample (fun i => avg l U (T i)) := by
  funext x
  unfold sample avg
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (h i).int p x)]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [BorelSpace E] [Nonempty ι] [NormedAddCommGroup E] in
theorem sample_rms {μ : Measure E} {m b : ι → ℝ}
    (h : ∀ i, RMS μ (fun x => T i x - m i) (b i)) :
    RMS μ (fun x => sample T x - ((Fintype.card ι:ℝ)⁻¹ * ∑ i, m i : ℝ))
      ((Fintype.card ι:ℝ)⁻¹ * ∑ i, b i) := by
  have t := (RMS.total univ (h:=fun i x => T i x - m i) (k:=b) (fun i _ => h i)).scale
    (Fintype.card ι:ℂ)⁻¹
  simp only [norm_inv,Complex.norm_natCast,sum_sub_distrib,mul_sub] at t
  simp only [sample,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum]
  exact t

end Drum
end HH
