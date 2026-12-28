module

public import Holstein.LimitC

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

open Heat Flow

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {A U : Op I}

omit [Nonempty I] in
theorem spectral_pair (u : Resolves A U) (β : ℝ) :
    ((-β) • complexify A) * complexify Uᵀ =
      complexify Uᵀ * (β • diagonalC (levels A U)) := by
  rw [Matrix.smul_mul,← cMul,Matrix.mul_smul]
  ext i j
  rw [Matrix.smul_apply,Matrix.smul_apply,diagonalC,mul_diagonal]
  have h : (A * Uᵀ) i j = ev (U j) A * U j i := congrFun (u.2 j) i
  simp only [complexify,Matrix.map_apply,transpose_apply,h,levels,Complex.real_smul]
  push_cast
  ring

theorem spectral_heat (a : Aᵀ = A) (β : ℝ) :
    NormedSpace.exp ((-β) • complexify A) = complexify (kernel A β) := by
  let U := frame A
  have u : Resolves A U := complete a
  have h := heat_pass (spectral_pair u β)
  rw [ray_identity,← present_kernel a u,present] at h
  have i := congrArg (fun x => x * complexify U) h
  rw [Matrix.mul_assoc,← cMul,u.1.left,cIdentity,Matrix.mul_one,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← cMul,u.1.left,cIdentity,
    Matrix.one_mul,Matrix.mul_assoc,← cMul,u.1.left,cIdentity,Matrix.mul_one] at i
  exact i

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D R t μ β : ℝ} [Nonempty X]

omit [Nonempty X] in
theorem match_cut (w : Edge X → ℝ) (t μ β : ℝ) (K : ℕ) :
    cutZ w t μ β (fun _ _ => 1) (fun _ => 1) K = (Word.finite w t μ β K : ℂ) := by
  rw [cutZ,no_phase,spectral_heat (ham_sym ..),Matrix.one_mul,cTrace,Macro.kernel_trace (ham_sym ..)]
  rfl

theorem match_partition (hw : Budget w D) (t μ : ℝ) (b : 0 < β) :
    partitionC w t μ β (fun _ _ => 1) = (partition w t μ β : ℂ) := by
  have a : Allowed (X:=X) (fun _ _ => 1) 1 := ⟨zero_le_one,by simp⟩
  have p := (Complex.continuous_ofReal.tendsto _).comp (positive_limit hw b t μ)
  exact tendsto_nhds_unique (remove_cut hw a t μ b (compatible_one X))
    (p.congr fun k => (match_cut w t μ β k).symm)

end Product
end HH
