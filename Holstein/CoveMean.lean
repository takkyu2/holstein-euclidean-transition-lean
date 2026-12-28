module

public import Holstein.CoveRoll

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Cove

open scoped ENNReal
open Sea
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {A B : E → ℝ≥0∞} {x v : E} {l : List E}

def scale (l : List E) := (volume Arc.band)⁻¹ ^ l.length

def mean (l : List E) (A : E → ℝ≥0∞) (x : E) := scale l * circle l A x

theorem band_size : volume Arc.band = ENNReal.ofReal (2*π) := by
  rw [Arc.band,Real.volume_Ioc,sub_neg_eq_add,two_mul]

theorem band_nz : volume Arc.band ≠ 0 := by
  rw [band_size];exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)

theorem band_fin : volume Arc.band ≠ ∞ := by rw [band_size];exact ENNReal.ofReal_ne_top

omit [MeasurableSpace E] [BorelSpace E] in
theorem mean_const (l : List E) (c : ℝ≥0∞) (x : E) : mean l (fun _ => c) x = c := by
  have q : circle l (fun _ => c) x = (volume Arc.band)^l.length * c := by
    induction l generalizing x with
    | nil => simp [circle]
    | cons u l ih =>
      simp only [circle,List.length_cons,ih,setLIntegral_const,pow_succ]
      ac_rfl
  rw [mean,q,scale,← mul_assoc,← mul_pow,ENNReal.inv_mul_cancel band_nz band_fin,one_pow,one_mul]

theorem mean_mul (l : List E) (a : Measurable A) (c : ℝ≥0∞) (x : E) :
    mean l (fun y => c*A y) x = c*mean l A x := by
  rw [mean,circle_mul _ a,mean,mul_left_comm]

theorem mean_sum {ι : Type} [Fintype ι] (l : List E)
    {g : ι → E → ℝ≥0∞} (m : ∀ i, Measurable (g i)) (x : E) :
    mean l (fun y => ∑ i, g i y) x = ∑ i, mean l (g i) x := by
  rw [mean,circle_sum _ m,mul_sum];rfl

end Cove
end HH
