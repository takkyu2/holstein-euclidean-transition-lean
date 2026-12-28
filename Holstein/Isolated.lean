module

public import Holstein.CellShuffle

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Layer

open Matrix Heat Flow Macro

variable {B I : Type} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]

def islands (B I : Type) [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
    (h : ℝ) : Op (Spins (B × I)) :=
  -(∑ b : B, ∑ e : Edge I, bond (internal b e) recovery) - h • diagonal axial

theorem islands_T (B I : Type) [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
    (h : ℝ) : (islands B I h)ᵀ = islands B I h := by
  simp only [islands,transpose_sub,transpose_neg,transpose_sum,transpose_smul,bond_T,
    recovery_sym,diagonal_transpose]

theorem inside_cell (b : B) (h : ℝ) :
    inside b (EndTrace.completeCell I h) =
      -(∑ e : Edge I, inside b (bond e recovery)) - h • inside b (diagonal axial) := by
  ext s t
  simp only [inside,embed,EndTrace.completeCell,Flow.spin,one_pow,one_smul,of_apply,
    Matrix.sub_apply,Matrix.neg_apply,Matrix.sum_apply,Matrix.smul_apply]
  split <;> simp

theorem disconnected (B I : Type) [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
    (h : ℝ) :
    pull (flatten B I) (islands B I h) = array B (EndTrace.completeCell I h) := by
  have g := internal_axis (I:=I) (B:=B)
  rw [array]
  simp only [inside_cell,sum_sub_distrib,sum_neg_distrib,← internal_bond,← Finset.smul_sum]
  change _ = _ - h • array B (diagonal axial)
  rw [← g]
  ext s t
  simp only [islands,pull_app,Matrix.sub_apply,Matrix.neg_apply,Matrix.sum_apply,
    Matrix.smul_apply]

theorem free_islands (B I : Type) [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
    (h β : ℝ) : logZ (islands B I h) β = size B * logZ (EndTrace.completeCell I h) β := by
  rw [← pull_log (flatten B I) (islands_T B I h),disconnected]
  exact log_array B (spin_sym ..) β

end Layer
end HH
