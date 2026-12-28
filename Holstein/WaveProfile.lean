module

public import Holstein.WaveProjection

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}

def Elastic (U : E → ℝ) (k R : ℝ) :=
  Lip ⊤ (fun x => k/2 * ‖x‖^2) U R

structure Penalty (I : Submodule ℝ E) (P : E → ℝ) : Prop where
  nn : ∀ x, 0 ≤ P x
  scales : ∀ (s : ℝ) (x), P (s • x) = s^2*P x
  same : ∀ x, ∀ y ∈ I, P (x+y) = P x

structure Profile (I : Submodule ℝ E) (k m : ℝ) (P : E → ℝ) (U : E → ℝ) : Prop where
  valid : Penalty I P
  strong : 0 < k - m
  err : 0 ≤ m
  lines : Lines U
  lo : ∀ v, lower U v ((k-m)*‖v‖^2-P v)
  hi : ∀ v, upper U v ((k+m)*‖v‖^2)

theorem Penalty.off (p : Penalty I P) (h : v ∈ I) : P v = 0 := by
  have z := p.scales 0 0
  have j := p.same 0 v h
  simp at z j
  exact j.trans z

variable (p : Profile I k m P U)
include p

theorem Profile.rigid (g : J ≤ I) : Stiff J (k-m) U := by
  refine ⟨p.lines,p.strong,?_,fun v => ⟨P v,?_⟩⟩
  · intro v h x
    simpa only [p.valid.off (g h),sub_zero] using p.lo v x
  intro s r z h x
  refine le_trans ?_ (p.lo _ x)
  rw [p.valid.same _ _ (g h),p.valid.scales]
  have a := mul_le_mul_of_nonneg_right (show s^2 ≤ 1 by
    nlinarith only [sq_abs s,pow_le_pow_left₀ (abs_nonneg s) r 2]) (p.valid.nn v)
  linarith only [a,mul_nonneg p.strong.le (sq_nonneg ‖s • v+z‖)]

theorem Profile.round_of : round I k m U := by
  intro v h x
  have a := p.lo v x
  rw [p.valid.off h] at a
  rw [abs_le];constructor <;> linarith only [a,p.hi v x]

end Wave
end HH
