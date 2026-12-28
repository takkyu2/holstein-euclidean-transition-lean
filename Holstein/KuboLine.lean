module

public import Holstein.KuboPrice

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Kubo

open Heat Flow Matrix Word
variable {I : Type} [Fintype I] [DecidableEq I] {H U A B : Op I} {β s r : ℝ}

def point (U A : Op I) (i j : I) := (U j ⬝ᵥ (A *ᵥ U i)) ^ 2

def panel (U A : Op I) (f : I → I → ℝ) := ∑ i, ∑ j, f i j * point U A i j

omit [DecidableEq I] in
theorem flip (U A : Op I) (f : I → I → ℝ) :
    panel U Aᵀ f = panel U A (fun i j => f j i) := by
  rw [panel,panel,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [point,point,dotProduct_mulVec,vecMul_transpose,dotProduct_comm]

omit [DecidableEq I] in
theorem panel_linear (U A : Op I) (f g : I → I → ℝ) (r : ℝ) :
    panel U A (fun i j => f i j + r * g i j) = panel U A f + r * panel U A g := by
  simp only [panel,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]

omit [DecidableEq I] in
theorem panel_mono (U A : Op I) {f g : I → I → ℝ} (t : ∀ i j, f i j ≤ g i j) :
    panel U A f ≤ panel U A g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (t i j) (sq_nonneg _)

def energyDiff (H U : Op I) (i j : I) := ev (U j) H - ev (U i) H

variable (a : Hᵀ = H) (u : Resolves H U)
include u

theorem mass_panel (A : Op I) (β : ℝ) :
    Heat.average H U β (fun i => mass (A *ᵥ U i)) =
      panel U A (fun i _ => Heat.prob H U β i) := by
  simp only [Heat.average,panel,← Finset.mul_sum,point,u.1.parseval]

include a

theorem step_energy (A : Op I) (i j : I) :
    U j ⬝ᵥ (br H A *ᵥ U i) = energyDiff H U i j * (U j ⬝ᵥ (A *ᵥ U i)) := by
  rw [br,sub_mulVec,dotProduct_sub,← mulVec_mulVec,← mulVec_mulVec,u.2,
    dotProduct_mulVec,← mulVec_transpose,a,u.2,smul_dotProduct,mulVec_smul,dotProduct_smul]
  simp only [energyDiff,smul_eq_mul,sub_mul]

theorem bracket_panel (A : Op I) (β : ℝ) :
    Heat.average H U β (fun i => ev (U i) (Aᵀ * br H A)) =
      panel U A (fun i j => Heat.prob H U β i * energyDiff H U i j) := by
  simp only [Heat.average,panel]
  refine sum_congr rfl fun i _ => ?_
  rw [ev_mul,transpose_transpose,← u.1.dot,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by rw [step_energy a u,point];ring

omit a in
theorem comm_panel (A : Op I) (β : ℝ) :
    Heat.average H U β (fun i => ev (U i) (br Aᵀ A)) =
      panel U A (fun i j => Heat.prob H U β i - Heat.prob H U β j) := by
  simp only [br,ev_sub,ev_mul,transpose_transpose,← mass_dot,av_sub,mass_panel u,flip]
  simp only [panel,sub_mul,sum_sub_distrib]

theorem reaction_panel (A : Op I) (β : ℝ) :
    Heat.average H U β (fun i => ev (U i) (reaction H A)) =
      panel U A (fun i j => (Heat.prob H U β i - Heat.prob H U β j)*energyDiff H U i j) := by
  have z := bracket_panel a u Aᵀ β
  rw [transpose_transpose,flip] at z
  simp only [local_reaction a,ev_add,ev_T,av_add,bracket_panel a u,z]
  simp only [panel,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold energyDiff; ring

end Kubo
end HH
