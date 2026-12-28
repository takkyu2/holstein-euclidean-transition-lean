module

public import Holstein.VacTangent

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Vacancy

open Heat Flow Matrix Word Kubo
variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}
    {x : Site X} {e : Edge X} {b : Bool}

/-- A test for occupation. It acts as the identity on the oscillator
in the displaced frame. It is distinct from the physical pair. -/
def switch (b : Bool) (K : ℕ) := tensor (unitM (false,!b) (false,b)) (1 : Op (Ph K))

def mode (b : Bool) (i : Ion K) : ℝ := if i.1 = (false,b) then 1 else 0

theorem small (b : Bool) (K : ℕ) : Bnd (switch b K) 1 :=
  ((unitM_bound _ _).tensor' Bnd.one).mono (one_mul _).le

theorem reverse (b : Bool) (K : ℕ) : (switch b K)ᵀ = switch (!b) K := by
  ext i j
  simp [switch,tensor,unitM,Matrix.one_apply,and_comm,eq_comm]

theorem norm (b : Bool) (K : ℕ) :
    (switch b K)ᵀ * switch b K = diagonal (mode b) := by
  ext ⟨i,p⟩ ⟨j,q⟩
  by_cases a : i = (false,b)
  · subst i
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    simp [switch,tensor,unitM,Matrix.one_apply,Fintype.sum_prod_type,
      diagonal_apply,mode,mul_ite,ite_and,eq_comm]
  simp [Matrix.mul_apply,switch,tensor,unitM,diagonal_apply,mode,a]

theorem hit {i j : Basis X K} (h : loc x (switch true K) i j ≠ 0) :
    (∀ y, y ≠ x → i y = j y) ∧ (i x).1 = (false,false) ∧
      (j x).1 = (false,true) ∧ (i x).2 = (j x).2 := by
  simp only [loc,embed,of_apply] at h
  split at h
  · next a =>
    refine ⟨fun y e => (Function.update_of_ne e ..).symm.trans (congrFun a y),?_⟩
    simpa [switch,tensor,unitM,Matrix.one_apply,and_assoc,and_comm,and_left_comm] using h
  exact (h rfl).elim

theorem measure (x : Site X) (b : Bool) (v : Vec (Basis X K)) :
    mass (loc x (switch b K) *ᵥ v) = mean v (fun i => mode b (i x)) := by
  rw [← mean_diag,← loc_diag,← norm,loc_mul,← loc_T,ev_mul,transpose_transpose,mass_dot]

end Vacancy
end HH
