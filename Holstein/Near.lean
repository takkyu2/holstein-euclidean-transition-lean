module

public import Holstein.TraceDual

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

variable {I : Type} [Fintype I] {M N P Q : COp I} {a b c d : ℝ}

def Near (M N : COp I) (a b : ℝ) : Prop :=
  OpBound M a ∧ OpBound N a ∧ Dual (M-N) b

theorem Near.refl (m : OpBound M a) : Near M M a 0 := ⟨m,m,by rw [sub_self];exact Dual.zero⟩

theorem Near.mul (m : Near M N a b) (n : Near P Q c d) : Near (M*P) (N*Q) (a*c) (b*c+a*d) := by
  refine ⟨m.1.mul n.1,m.2.1.mul n.2.1,?_⟩
  rw [show M*P-N*Q = (M-N)*P+N*(P-Q) by rw [Matrix.sub_mul,Matrix.mul_sub];abel]
  exact (m.2.2.right n.1).add (n.2.2.left m.2.1)

theorem Near.distance [DecidableEq I] (m : Near M N a b) :
    dist (trace M) (trace N) ≤ b := by
  have q := m.2.2 _ 1 unit_id.op
  rw [Matrix.mul_one,trace_sub,mul_one] at q
  rwa [dist_eq_norm]

theorem real_hs (A : Op I) : Bnd A (hsn (complexify A)) := by
  have s := hs_nn (complexify A)
  refine Bnd.of_sq (sqrt_nonneg _) fun v => ?_
  rw [hsn,sq_sqrt s,hs2_real,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← len_sq (A i),← len_sq v,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (cs ..) _

theorem real_difference (M N : Op I) :
    hsn (complexify M - complexify N) = √(∑ i, mass (M i - N i)) := by
  have e : complexify M - complexify N = complexify (M-N) := by
    ext i j; simp [complexify]
  rw [e,hsn,hs2_real]
  rfl

theorem near_square (M N : Op I) {a : ℝ}
    (m : hsn (complexify M) ≤ a) (n : hsn (complexify N) ≤ a) :
    Near (complexify (M*M)) (complexify (N*N)) (a*a)
      (√(∑ i, mass (M i - N i))*(hsn (complexify M) + hsn (complexify N))) := by
  rw [cMul,cMul,← real_difference]
  have u := (op_complex (real_hs M)).mono m
  have v := (op_complex (real_hs N)).mono n
  exact ⟨u.mul u,v.mul v,dual_square _ _⟩

end Word
end HH
