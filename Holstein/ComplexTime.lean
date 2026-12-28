module

public import Holstein.HeatHS

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Transport

open Matrix Heat Flow Word Macro

variable {I : Type} [Fintype I] [DecidableEq I]
    {E : I → ℝ} {A B M P Q : COp I} {z : ℂ} {u v : ℝ}

variable {f g : ℂ → ℂ}

theorem strip_sub (a : Strip u f) (b : Strip u g) :
    Strip u (fun z => f z - g z) := by
  obtain ⟨p,x,m⟩ := a
  obtain ⟨q,y,n⟩ := b
  exact ⟨p.sub q,x+y,fun z s t => (norm_sub_le ..).trans (add_le_add (m z s t) (n z s t))⟩

def damp (m : ℝ) (z : ℂ) := Complex.exp (z*z+m*z)

theorem damp_norm (m : ℝ) (z : ℂ) :
    ‖damp m z‖ = exp (2*z.re^2+m*z.re-‖z‖^2) := by
  simp only [damp,Complex.norm_exp,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.sq_norm,Complex.normSq_apply]
  congr 1;ring

theorem damp_strip (m : ℝ) (hm : 0 ≤ m) : Strip (1/2) (damp m) := by
  refine ⟨by unfold damp;fun_prop,exp (1+m),fun z h l => ?_⟩
  rw [damp_norm,exp_le_exp]
  nlinarith [sq_nonneg ‖z‖]

def relay (E : I → ℝ) (A P Q : COp I) (z : ℂ) :=
  trace (flux E A z * P * ray E (1-z) * Q)

theorem relay_strip (E : I → ℝ) (A P Q : COp I) : Strip (1/2) (relay E A P Q) := by
  have d := heat_strip (1/2) E
  have b : MatStrip (1/2) (fun z => ray E (1-z)) := by
    intro i j
    have u := (heat_strip 1 E i j).flip
    rw [Complex.ofReal_one] at u
    obtain ⟨a,x,p⟩ := u
    exact ⟨a,x,fun z h l => p z h (by linarith)⟩
  have c : MatStrip (1/2) (flux E A) :=
    fun i j => strip_sub ((d.mul (mat_const _ A)) i j) (((mat_const _ A).mul d) i j)
  exact (((c.mul (mat_const _ P)).mul b).mul (mat_const _ Q)).trace

theorem at_zero (E : I → ℝ) (a : UnitBound A) (p : UnitBound P) (q : UnitBound Q)
    (h : z.re = 0) : ‖relay E A P Q z‖ ≤ 2 * traceZ E 1 := by
  have u := unitary E h
  have t := unitary E (z:=-z) (by simp [h])
  have b (M : COp I) (m : UnitBound M) :
      ‖trace (M * P * ray E (1-z) * Q)‖ ≤ traceZ E 1 := by
    rw [show ray E (1-z) = ray E (-z) * ray E 1 by rw [← ray_add];congr 1;ring,
      ← Matrix.mul_assoc]
    simpa using one_slot E ((m.mul p).mul t) q 1
  rw [relay,flux,sub_mul,sub_mul,sub_mul,trace_sub,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (b _ (u.mul a)) (b _ (a.mul u)))

end Transport
end HH
