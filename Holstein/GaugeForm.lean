module

public import Holstein.MatchC
public import Holstein.ThermalSlide

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Gauge

open Word Matrix Product Heat Flow Macro Transport

variable {I : Type} [Fintype I] [DecidableEq I] {A H U F : Op I} {p : I → ℝ} {a β : ℝ}


omit [DecidableEq I] in
theorem real_form (A : Op I) (v : I → ℂ) :
    form (complexify A) v =
      ev (fun i => (v i).re) A + ev (fun i => (v i).im) A := by
  simp only [form,innerC,ev,complexify,mulVec,dotProduct,map_apply,Complex.re_sum,
    Complex.mul_re,Complex.mul_im,Complex.im_sum,Complex.ofReal_im,Complex.ofReal_re,
    Complex.conj_re,Complex.conj_im,zero_mul,sub_zero,add_zero,neg_mul,sub_neg_eq_add,
    sum_add_distrib]

omit [DecidableEq I] in
theorem quadratic (A U : Op I) (v : Vec I) : ev v (rot U A) = ev (Uᵀ *ᵥ v) A := by
  rw [rot,Matrix.mul_assoc,ev_mul,← mulVec_mulVec]
  rfl

theorem compare_rot (u : Ortho U)
    (h : ∀ v, ev v A ≤ ev v H + a * mass v) (v : I → ℂ) :
    form (coord U A) v ≤ form (coord U H) v + a*squares v := by
  have q (w : Vec I) : ev w (rot U A) ≤ ev w (rot U H) + a * mass w := by
    rw [quadratic,quadratic]
    have p : mass (Uᵀ *ᵥ w) = mass w := u.T.parseval w
    simpa only [p] using h (Uᵀ *ᵥ w)
  rw [coord,coord,real_form,real_form,Word.expand,mul_add]
  linarith only [q (fun i => (v i).re),q (fun i => (v i).im)]

theorem diagonalization (u : Resolves H U) (β : ℝ) :
    coord U ((-β) • H) = diagonalC (spec H U β) := by
  rw [coord,rot_scale,rot_of_eigen u.1 _ u.2]
  ext i j
  by_cases e : i=j <;> simp [e,spec,diagonalC,complexify]

end Gauge
end HH
