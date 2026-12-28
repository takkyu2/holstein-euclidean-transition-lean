module

public import Holstein.ClockBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Transport

open Matrix Heat Flow Word Macro


variable {I : Type} [Fintype I] [DecidableEq I] {H U A : Op I}

def double (H A : Op I) := br Aᵀ (br H A)
def spec (H U : Op I) (β : ℝ) := fun i => β * ev (U i) H
def coord (U A : Op I) := complexify (rot U A)

omit [DecidableEq I] in
theorem present_coord (U A : Op I) : present U (complexify A) = coord U A := by
  rw [present,coord,rot,cMul,cMul]

omit [DecidableEq I] in
theorem coord_dot (U A : Op I) (i : I) : rot U A i i = ev (U i) A := by
  rw [rot,Matrix.mul_assoc];rfl

theorem entry_dbl (A : Op I) (E : I → ℝ) (i) :
    double (diagonal E) A i i = ∑ j, ((E j-E i) * A j i ^ 2 + (E j-E i) * A i j ^ 2) := by
  rw [double,br,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [transpose_apply,transpose_apply,br_diag,br_diag]
  ring

theorem form_identity (A : Op I) (E : I → ℝ) :
    gapForm E (complexify A) =
      ∑ i, exp (-(E i)) * double (diagonal E) A i i := by
  simp only [gapForm,complexify,Matrix.map_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    entry_dbl,Finset.mul_sum,mul_add,sum_add_distrib]
  rw [sum_comm (f:=fun i j => exp (-(E i)) * ((E j-E i) * A j i ^ 2)),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold drag;ring

theorem double_coord (a : Resolves H U) (A : Op I) (β : ℝ) :
    double (diagonal (spec H U β)) (rot U A) = rot U (β • double H A) := by
  have y : diagonal (spec H U β) = rot U (β • H) := by
    rw [rot_scale,rot_of_eigen a.1 _ a.2]
    ext i j
    by_cases e : i=j <;> simp [e,spec]
  rw [double,double,y,← rot_T,← rot_br a.1,← rot_br a.1,br_smulL,br_smulR]

theorem thermal_bracket (a : Resolves H U) (A : Op I) (β : ℝ) :
    gapForm (spec H U β) (coord U A) =
      ∑ i, weight H U β i * (β * ev (U i) (double H A)) := by
  rw [coord,form_identity,double_coord a]
  exact sum_congr rfl fun i _ => by rw [coord_dot,ev_smul,weight,spec,neg_mul]

omit [DecidableEq I] in
theorem spec_trace (H U : Op I) (β : ℝ) : traceZ (spec H U β) 1 = Z H U β := by
  simp only [traceZ,spec,one_mul,Z,weight,neg_mul]

theorem thermal_small (a : Resolves H U) {β C m : ℝ} (p : 0 ≤ β)
    (w : Bnd (double H A) C) (z : 4 * exp (1+m) * (β*C) ≤ 1) :
    Small (spec H U β) (coord U A) m := by
  rw [Small,thermal_bracket a,spec_trace,Z,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have v := w.expect (U i)
  rw [a.1.mass_eq,mul_one] at v
  rw [mul_left_comm]
  apply mul_le_of_le_one_right (weight_pos ..).le
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans v) p) (by positivity)) z

end Transport
end HH
