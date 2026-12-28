module

public import Holstein.FiniteT2

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

variable {I : Type} [Fintype I] {M N P Q : COp I} {a b c d : ℝ}

def OpBound {I : Type} [Fintype I] (M : COp I) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ v, squares (M *ᵥ v) ≤ a^2*squares v

theorem UnitBound.op (m : UnitBound M) : OpBound M 1 :=
  ⟨zero_le_one,fun v => by simpa using m v⟩

theorem OpBound.mul (m : OpBound M a) (n : OpBound N b) : OpBound (M * N) (a*b) := by
  refine ⟨mul_nonneg m.1 n.1,fun v => ?_⟩
  rw [← mulVec_mulVec,mul_pow,mul_assoc]
  exact (m.2 _).trans (mul_le_mul_of_nonneg_left (n.2 _) (sq_nonneg _))

theorem OpBound.mono (m : OpBound M a) (e : a ≤ b) : OpBound M b :=
  ⟨m.1.trans e,fun v => (m.2 v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ m.1 e _) (sum_nonneg fun _ _ => sq_nonneg _))⟩

theorem OpBound.right (m : OpBound M a) (n : UnitBound N) : OpBound (M * N) a := by
  simpa only [mul_one] using m.mul n.op

theorem OpBound.left (m : OpBound M a) (n : UnitBound N) : OpBound (N * M) a := by
  simpa only [one_mul] using n.op.mul m

theorem op_complex {A : Op I} (h : Bnd A a) : OpBound (complexify A) a := by
  refine ⟨h.1, fun v => ?_⟩
  have p : (fun i => ((complexify A *ᵥ v) i).re) = A *ᵥ fun i => (v i).re := by
    funext i; simp [complexify,mulVec,dotProduct]
  have q : (fun i => ((complexify A *ᵥ v) i).im) = A *ᵥ fun i => (v i).im := by
    funext i; simp [complexify,mulVec,dotProduct]
  rw [expand,p,q,expand,mul_add]
  exact add_le_add (h.sq _) (h.sq _)

def hs2 (M : COp I) := ∑ j, squares (M.col j)

def hsn (M : COp I) := √(hs2 M)

theorem hs_nn (M : COp I) : 0 ≤ hs2 M := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem hs2_rows (M : COp I) : hs2 M = ∑ i, squares (M i) := by
  unfold hs2 squares
  rw [sum_comm]
  rfl

theorem hs2_real (A : Op I) : hs2 (complexify A) = ∑ i, mass (A i) := by
  simp only [hs2_rows,squares,complexify,map_apply,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,mass]

theorem hs_product (m : OpBound M a) (N : COp I) : hsn (M*N) ≤ a*hsn N := by
  have q : hs2 (M*N) ≤ a^2*hs2 N := by
    rw [hs2,hs2,Finset.mul_sum]
    exact sum_le_sum fun j _ => m.2 (N.col j)
  apply (sqrt_le_sqrt q).trans_eq
  rw [Real.sqrt_mul (sq_nonneg _),sqrt_sq m.1,hsn]

end Word
end HH
