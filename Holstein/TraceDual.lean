module

public import Holstein.ComplexBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

variable {I : Type} [Fintype I] {M N P Q : COp I} {a b c d : ℝ}

theorem hs_trace (M N : COp I) : ‖trace (M*N)‖ ≤ hsn M * hsn N := by
  let f (x : I × I) := ‖M x.1 x.2‖
  let g (x : I × I) := ‖N x.2 x.1‖
  have e : trace (M*N) = ∑ x : I × I, M x.1 x.2 * N x.2 x.1 := by
    simp only [trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  have p : hsn M = len f := by
    simp only [hsn,hs2_rows,squares,len,mass,Fintype.sum_prod_type,f]
  have q : hsn N = len g := by
    simp only [hsn,hs2,squares,len,mass,Fintype.sum_prod_type,g,Matrix.col_apply]
  rw [e,p,q]
  refine (norm_sum_le ..).trans (le_trans ?_ ((le_abs_self _).trans (cs f g)))
  simp only [norm_mul,f,g,dotProduct,le_refl]

def Dual (M : COp I) (a : ℝ) : Prop :=
  ∀ (F : COp I) (b : ℝ), OpBound F b → ‖trace (M * F)‖ ≤ a*b

theorem Dual.zero : Dual (0:COp I) 0 := fun _ _ _ => by simp

theorem Dual.add (m : Dual M a) (n : Dual N b) : Dual (M+N) (a+b) := by
  intro F x h
  rw [Matrix.add_mul,trace_add,add_mul]
  exact (norm_add_le ..).trans (add_le_add (m F x h) (n F x h))

theorem Dual.right (m : Dual M a) (n : OpBound N b) : Dual (M*N) (a*b) := by
  intro F x h
  rw [Matrix.mul_assoc,mul_assoc]
  exact m _ _ (n.mul h)

theorem Dual.left (m : Dual M a) (n : OpBound N b) : Dual (N*M) (b*a) := by
  intro F x h
  rw [trace_mul_cycle,trace_mul_comm,show b*a*x = a*(x*b) by ring]
  exact m _ _ (h.mul n)

theorem hs_dual (M N : COp I) : Dual (M*N) (hsn M*hsn N) := by
  intro F b h
  rw [trace_mul_cycle]
  refine (hs_trace _ _).trans ((mul_le_mul_of_nonneg_right (hs_product h M)
    (sqrt_nonneg (hs2 N))).trans_eq ?_)
  unfold hsn
  ring

theorem dual_square (M N : COp I) :
    Dual (M*M-N*N) (hsn (M-N)*(hsn M + hsn N)) := by
  rw [show M*M-N*N = (M-N)*M + N*(M-N) by
    rw [Matrix.sub_mul,Matrix.mul_sub];abel,mul_add,mul_comm (hsn (M-N)) (hsn N)]
  exact (hs_dual _ _).add (hs_dual _ _)

end Word
end HH
