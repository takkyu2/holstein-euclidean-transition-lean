module

public import Holstein.BundleBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bundle

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]


def rel {R : Type} (e : I ≃ J) (A : Matrix J J R) := A.submatrix e e

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem rel_at {R : Type} (e : I ≃ J) (A : Matrix J J R) (i j : I) :
    rel e A i j = A (e i) (e j) := rfl

omit [DecidableEq I] [DecidableEq J] in
theorem rel_mul {R : Type} [CommSemiring R] (e : I ≃ J) (A B : Matrix J J R) :
    rel e (A*B) = rel e A * rel e B := by
  ext i j
  exact (Equiv.sum_comp e (fun k => A (e i) k * B k (e j))).symm

def isoC (e : I ≃ J) : COp J →+* COp I where
  toFun := rel e
  map_one' := by ext i j;simp [rel_at,Matrix.one_apply]
  map_zero' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := rel_mul _

theorem rel_exp (e : I ≃ J) (A : COp J) :
    rel e (NormedSpace.exp A) = NormedSpace.exp (rel e A) := by
  refine NormedSpace.map_exp (isoC e) ?_ _
  let f : COp J →ₗ[ℂ] COp I :=
    { toFun := rel e, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact f.continuous_of_finiteDimensional

omit [DecidableEq I] [DecidableEq J] in
theorem rel_trace (e : I ≃ J) (A : COp J) :
    trace (rel e A) = trace A := Equiv.sum_comp e (fun j => A j j)

theorem rel_heat (e : I ≃ J) (A F : COp J) :
    trace (F * NormedSpace.exp A) = trace (rel e F * NormedSpace.exp (rel e A)) := by
  rw [← rel_exp,← rel_mul,rel_trace]

omit [DecidableEq I] [DecidableEq J] in
theorem rel_bound (e : I ≃ J) {A : COp J} {C : ℝ} (h : OpBound A C) :
    OpBound (rel e A) C := by
  refine ⟨h.1,fun u => ?_⟩
  let v := u ∘ e.symm
  have a (i : I) : (rel e A *ᵥ u) i = (A *ᵥ v) (e i) := by
    exact Fintype.sum_equiv e _ _ fun j => by simp only [rel_at,v,Function.comp_apply,
      Equiv.symm_apply_apply]
  have b := h.2 v
  rw [squares,squares,← Equiv.sum_comp e (fun j => ‖(A *ᵥ v) j‖^2),
    ← Equiv.sum_comp e (fun j => ‖v j‖^2)] at b
  simpa only [squares,a,v,Function.comp_apply,Equiv.symm_apply_apply] using b

end Bundle
end HH
