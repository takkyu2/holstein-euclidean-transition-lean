module

public import Holstein.Curvature

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D R t μ β : ℝ}

theorem conjugate_edge (K : ℕ) (e : Edge X) (z : Bool → ℂ) :
    (edgeC K e z)ᴴ = (edgeC K e (fun r => conj (z r)))ᵀ := by
  ext i j
  simp [edgeC,complexify]

omit [Fintype X] [DecidableEq X] in
theorem phase_star (A : Edge X → ℝ) (s : ℝ) (e : Edge X) :
    (fun r => conj (peierls A s e r)) = peierls A (-(s:ℂ)) e := by
  funext r
  rw [peierls,peierls,← Complex.exp_conj]
  simp [map_ofNat]

theorem real_heat (K : ℕ) (w : Edge X → ℝ) (t μ β : ℝ) (A : Edge X → ℝ) (s : ℝ) :
    (generator K w t μ β (peierls A s))ᴴ = generator K w t μ β (peierls A s) := by
  have h := congrArg Matrix.transpose (reflect_heat K w t μ β A (s:ℂ))
  rw [transpose_transpose] at h
  have d : (complexify (diagonal total : Op (Basis X K)))ᴴ =
      (complexify (diagonal total : Op (Basis X K)))ᵀ := by
    ext; simp only [conjTranspose_apply,transpose_apply,complexify,map_apply,Complex.star_def,Complex.conj_ofReal]
  have g (E : Basis X K → ℝ) : (diagonalC E)ᴴ = (diagonalC E)ᵀ := by
    ext; simp [diagonalC,diagonal_apply,apply_ite conj]
  refine Eq.trans ?_ h
  simp only [generator,shiftC,kineticC,conjTranspose_add,conjTranspose_smul,star_trivial,
    conjTranspose_sum,conjugate_edge,phase_star,g,d,transpose_add,transpose_smul,transpose_sum]

variable {I : Type} [Fintype I] [DecidableEq I] {M : COp I}

theorem square_heat (h : Mᴴ = M) :
    NormedSpace.exp M = (NormedSpace.exp ((1/2:ℝ) • M))ᴴ * NormedSpace.exp ((1/2:ℝ) • M) := by
  rw [← Matrix.exp_conjTranspose,conjTranspose_smul,star_trivial,h,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,add_halves,one_smul]

theorem trace_square (h : Mᴴ = M) :
    trace (NormedSpace.exp M) = (hs2 (NormedSpace.exp ((1/2:ℝ) • M)) : ℂ) := by
  rw [square_heat h,trace,hs2,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [diag_apply,Matrix.mul_apply,conjTranspose_apply,squares,Complex.ofReal_sum,col_apply]
  refine sum_congr rfl fun j _ => ?_
  simp [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]

end Product
end HH
