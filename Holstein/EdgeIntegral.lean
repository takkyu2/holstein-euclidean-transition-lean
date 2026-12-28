module

public import Holstein.TwoHalves

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Bridge

open MeasureTheory Matrix Heat Flow Word Macro Transport EndTrace Moment Phase T5

def microSum (p q : Point) (A : ℝ) (a s r : Bool) (u : ℝ) :=
  ∑ d, ∑ b, ∑ γ, ∑ η, channelValue p q A d a b s r η γ u

def groupWeight (p q : Point) (c A : ℝ) (a : Bool) : ℂ :=
  ∑ s, ∑ r, (c:ℂ)/J * ∫ u in Set.Ioi 0, microSum p q A a s r u

def pairedWeight (p q : Point) (c A : ℝ) := ∑ a, groupWeight p q c A a

theorem integrable_channel (p q : Point) (A : ℝ) (d a b s r η γ : Bool) :
    IntegrableOn (channelValue p q A d a b s r η γ) (Set.Ioi 0) := by
  unfold IntegrableOn
  have e := (lag_integrable s r)
  unfold IntegrableOn at e
  change Integrable (fun u => channelValue p q A d a b s r η γ u) _
  simp only [reduce_channel]
  split
  · exact (e.ofReal (𝕜:=ℂ)).const_mul _
  · exact integrable_zero _ _ _

theorem integrate_micro (p q : Point) (c A : ℝ) (a s r : Bool) :
    (c:ℂ)/J * (∫ u in Set.Ioi 0, microSum p q A a s r u) =
      2*c*coefficient p q A a s r * (if s=r then (Δ:ℂ) else 1) := by
  have h : (J:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr J_pos.ne'
  simp only [microSum,sum_spins]
  rw [integral_const_mul,integral_complex_ofReal,lag_integral]
  split <;> push_cast <;> field_simp

theorem pair_conj (A : ℝ) :
    pairPhase A true false + pairPhase A false true = 2 * (Real.cos A : ℂ) := by
  rw [Complex.ofReal_cos,Complex.cos]
  have h : pairPhase A true false = Complex.exp (-(A:ℂ) * Complex.I) := by
    rw [pairPhase]
    congr 1
    simp [sign]
    ring
  have k : pairPhase A false true = Complex.exp ((A:ℂ) * Complex.I) := by
    rw [pairPhase]
    congr 1
    simp [sign]
    ring
  rw [h,k]
  ring

end Bridge
end HH
