module

public import Holstein.RealityC

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {M : COp I}

theorem pinned_column [Nonempty I] (u : I) (a : ℝ)
    (m : ∀ i, M i u = if i = u then (a:ℂ) else 0) :
    NormedSpace.exp M u u = (exp a : ℂ) := by
  let P : COp I := diagonal fun i => if i = u then 1 else 0
  have e : M * P = P * (a • (1 : COp I)) := by
    ext i j
    unfold P
    rw [mul_diagonal,diagonal_mul,Matrix.smul_apply,Matrix.one_apply]
    by_cases k : j = u
    · subst j; rw [m]; split <;> simp [Complex.real_smul]
    · by_cases g : i = u <;> simp [g,k,Ne.symm]
  have p := heat_pass e
  rw [exp_const] at p
  have q := congrFun (congrFun p u) u
  simpa [P,Complex.real_smul] using q

theorem heat_lower [Nonempty I] (u : I) (a : ℝ) (h : Mᴴ = M)
    (m : ∀ i, M i u = if i = u then (a:ℂ) else 0) :
    exp a ≤ (trace (NormedSpace.exp M)).re := by
  let S := NormedSpace.exp ((1/2:ℝ) • M)
  have p : S u u = (exp (a/2) : ℂ) := by
    refine pinned_column u _ fun i => ?_
    rw [Matrix.smul_apply,m]
    split <;> simp [Complex.real_smul];ring
  rw [trace_square h,Complex.ofReal_re]
  have g : ‖S u u‖^2 ≤ squares (S.col u) := single_le_sum (f:=fun i => ‖S i u‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ u)
  rw [p,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,sq,← exp_add,add_halves] at g
  exact g.trans (single_le_sum (f:=fun j => squares (S.col j)) (fun _ _ => sq_nn _) (mem_univ u))

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D R t μ β : ℝ}

def emptyC (X : Type) (K : ℕ) : Basis X K := fun _ => vac false

theorem empty_edge (e : Edge X) (z : Bool → ℂ) (x : Basis X K) :
    edgeC K e z x (emptyC X K) = 0 := by
  have g (r γ : Bool) : JW e (Bridge.inbound K r γ) x (emptyC X K) = 0 := by
    by_contra h
    have a := (JW_ne h).2
    cases r <;> simp only [Bridge.inbound,Bool.false_eq_true,ite_false,ite_true,view,emptyC,
      directed,direction] at a <;>
      simp only [Mirror.creation,electron_single,tensor,Matrix.of_apply,
      Matrix.add_apply,Matrix.smul_apply,Matrix.transpose_apply] at a <;>
      simp [ionize,unitM,tensor,vac] at a
  simp [edgeC,complexify,g]

theorem empty_column (w : Edge X → ℝ) (t μ β : ℝ) (z : Hops X) (x : Basis X K) :
    generator K w t μ β z x (emptyC X K) =
      if x = emptyC X K then ((-β*μ*vol X : ℝ):ℂ) else 0 := by
  have e : energy (emptyC X K) = 0 := by simp [energy,emptyC,atom,vac]
  have u : total (emptyC X K) = -vol X := by
    simp [total,emptyC,charge,vac,sign,vol,Site,size]
  have q : kineticC K w z x (emptyC X K) = 0 := by
    simp [kineticC,Matrix.sum_apply,empty_edge]
  simp only [generator,shiftC,Matrix.add_apply,Matrix.smul_apply,diagonalC,complexify,
    map_apply,diagonal_apply,q]
  split
  next h => rw [h,e,u];simp [Complex.real_smul];ring
  · simp

end Product
end HH
