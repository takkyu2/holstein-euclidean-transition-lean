module

public import Holstein.SingletSign

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Bridge

open MeasureTheory Matrix Heat Flow Word Macro Transport EndTrace Moment Phase T5

def visit (a b s r η γ : Bool) (u : ℝ) : Visit Unit :=
  ⟨(a,()),(b,()),s,r,chip s η,chip r γ,0,0,u⟩
def channelValue (p q : Point) (A : ℝ) (d a b s r η γ : Bool) (u : ℝ) : ℂ :=
  half A (!s) * half A r *
    ((spinSign s η * spinSign r γ * exp (-u/4) *
      localValue p d (visit a b s r η γ u) *
      localValue q d (visit (!a) (!b) (!s) (!r) η γ u) : ℝ):ℂ)

def coefficient (p q : Point) (A : ℝ) (a s r : Bool) : ℂ :=
  pairPhase A s r *
    ((symbol (a,s,r) p * symbol (!a,!s,!r) q : ℝ):ℂ)

theorem is_aligned (d a b s r η γ : Bool) (u : ℝ) :
    aligned d (visit a b s r η γ u) ↔
      d = false ∧ b = a ∧ η = chip s (chip r γ) := by
  simp only [T5.aligned,visit]
  rw [eq_comm (a:=a),eq_comm (a:=chip r γ),chip_swap]

theorem opposite (s r : Bool) (u : ℝ) :
    exactAmp (!s) (!r) u = exactAmp s r u := by
  simp [exactAmp]

theorem compensated (p q u v w : ℝ) :
    exp (-u/4) * (exp (u/8)*p*v) * (exp (u/8)*q*w) = v*w*p*q := by
  have h : exp (-u/4) * exp (u/8) * exp (u/8) = 1 := by
    rw [← Real.exp_add,← Real.exp_add,show -u/4+u/8+u/8=0 by ring,Real.exp_zero]
  linear_combination p*q*v*w*h

theorem reduce_channel (p q : Point) (A : ℝ) (d a b s r η γ : Bool) (u : ℝ) :
    channelValue p q A d a b s r η γ u =
      if d = false ∧ b = a ∧ η = chip s (chip r γ) then
        coefficient p q A a s r * ((exactAmp s r u ^ 2 : ℝ):ℂ) else 0 := by
  rw [channelValue,phase_combine]
  split
  · next h =>
      have j : chip r γ = chip s η := ((chip_swap ..).mpr h.2.2).symm
      have k : aligned d (visit (!a) (!b) (!s) (!r) η γ u) :=
        ⟨h.1,congrArg Bool.not h.2.1.symm,by
          simp only [visit,chip_complement,j]⟩
      rw [sign_cancel j,one_mul,localValue,
        ite_eq_left ((is_aligned ..).mpr h),localValue,ite_eq_left k]
      simp only [visit,letterOf,opposite,compensated,coefficient,sq,Complex.ofReal_mul]
      ring
  · next h =>
      rw [localValue,ite_eq_right (mt (is_aligned ..).mp h)]
      simp

theorem sum_spins (p q : Point) (A : ℝ) (a s r : Bool) (u : ℝ) :
    (∑ d, ∑ b, ∑ γ, ∑ η, channelValue p q A d a b s r η γ u) =
      2 * coefficient p q A a s r * ((exactAmp s r u ^ 2 : ℝ):ℂ) := by
  simp only [reduce_channel,ite_and,← ite_sum_zero,sum_ite_eq',mem_univ,ite_true]
  simp
  ring

end Bridge
end HH
