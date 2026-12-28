module

public import Holstein.RelayMatch

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Relay

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle Transition

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {m K : ℕ}
    (D : Book ρ₀) (a : V → Color) (θ : V → ℝ)


def fieldAt (D : Book ρ₀) (m : ℕ) := size (Fin m) * J * D.h m

theorem fields (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (h : ℝ) :
    rel (sites m V) (diagonal (fun s => h * axialQ s)) =
      ∑ v : V, h • Bundle.slot v (diagonal (axial (X:=Fin m))) := by
  rw [rel_diagonal]
  ext i j
  simp only [Matrix.sum_apply,at_diag,Matrix.smul_apply,smul_eq_mul,diagonal_apply]
  by_cases k : i=j
  · simp only [ite_eq_left k,axialQ,Fintype.sum_prod_type (α₁:=V),axial,← Finset.mul_sum]
    rfl
  simp [k]

theorem spin_space (m : ℕ) (g : E → Arc V) :
    rel (sites m V) (reduction (wire m g) (fieldAt D m)) = reduced m D g := by
  have r (A B : Op (Low (Atom V m))) :
      rel (sites m V) (-A-B) = -rel (sites m V) A - rel (sites m V) B := rfl
  rw [reduction,r,costs,fields,reduced,reference]
  simp only [cell,completeCell,Flow.spin,one_pow,one_smul,slot_sub,slot_neg,slot_smul,
    sum_sub_distrib,sum_neg_distrib,fieldAt]
  abel

def joinSites (V : Type) (m K : ℕ) := flat V (Site (Fin m)) (Ion K)
def insertAll (m K : ℕ) (D : Book ρ₀) (a : V → Color) (u : V → ℂ) (θ : V → ℝ) :=
  rel (joinSites V m K).symm (pack (fun v => full m K D (a v) (u v) (θ v)))

omit [DecidableEq V] in
theorem ground_read (m K : ℕ) (u : V → ℂ) :
    (insertAll m K D a u θ).submatrix (ground K) (ground K) =
      rel (sites m V).symm (probes m D a u θ) := by
  ext i j
  simp only [submatrix_apply,insertAll,rel_at,probes,pack_apply,← Port.compress _ _ _ _ _ K]
  rfl

theorem spin_heat (m : ℕ) (g : E → Arc V) (u : V → ℂ) :
    trace (rel (sites m V).symm (probes m D a u θ) * NormedSpace.exp
      ((-spinBeta (Fin m) D.c) • complexify (reduction (wire m g) (fieldAt D m)))) =
      spinTrace m D g a u θ := by
  have inv (A : COp (Bundle.Box V m)) : rel (sites m V) (rel (sites m V).symm A) = A := by
    ext i j
    simp only [rel_at,Equiv.symm_apply_apply]
  rw [rel_heat (sites m V),inv,rel_scale,spinTrace,← spin_space]
  rfl

end Relay
end HH
