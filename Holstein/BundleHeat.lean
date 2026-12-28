module

public import Holstein.BundleSlot

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bundle

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]


def atSite (v : V) : COp I →+* COp (V → I) where
  toFun := slot v
  map_one' := slot_one _
  map_zero' := by ext i j;simp [slot_entry]
  map_add' := slot_sum _
  map_mul' := slot_mul _

theorem exp_slot (v : V) (A : COp I) :
    NormedSpace.exp (slot v A) = slot v (NormedSpace.exp A) := by
  refine (NormedSpace.map_exp (atSite v) ?_ A).symm
  let f : COp I →ₗ[ℂ] COp (V → I) :=
    { toFun := slot v, map_add' := slot_sum _, map_smul' := fun z M => slot_smul v z M }
  exact f.continuous_of_finiteDimensional

theorem pack_exp_partial (F : V → COp I) (s : Finset V) :
    NormedSpace.exp (∑ v ∈ s, slot v (F v)) =
      pack (fun v => if v ∈ s then NormedSpace.exp (F v) else 1) := by
  induction s using Finset.induction_on with
  | empty => simp [pack_one]
  | insert v s d ih =>
    have c : Commute (slot v (F v)) (∑ w ∈ s, slot w (F w)) := by
      unfold Commute SemiconjBy
      rw [Finset.mul_sum,Finset.sum_mul]
      exact sum_congr rfl fun w u => (independent (ne_of_mem_of_not_mem u d).symm _ _).eq
    rw [sum_insert d,Matrix.exp_add_of_commute _ _ c,ih,exp_slot,slot,pack_mul]
    congr 1
    funext w
    by_cases e : v = w
    · subst w;simp [d]
    simp [e,Ne.symm e]

def parallel (F : V → COp I) := ∑ v, slot v (F v)

theorem pack_run (F : V → COp I) (t : ℝ) :
    Mesh.run (parallel F) t = pack (fun v => Mesh.run (F v) t) := by
  simp only [Mesh.run,parallel,Finset.smul_sum,← slot_smul,pack_exp_partial,mem_univ,↓reduceIte]

end Bundle
end HH
