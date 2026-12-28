module

public import Holstein.MarksCharge

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Marks

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period

variable {m K N : ℕ} {W V E : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype E]


theorem hop_T (o : Layout W) (x y : W) :
    (hopMode K o x y)ᵀ = hopMode K o x y := by
  simp only [hopMode,transpose_sum,transpose_add,transpose_mul,transpose_transpose]
  exact sum_congr rfl fun _ _ => add_comm _ _

theorem symmetry (R : Trial ρ₀) (g : E → V × V) (o : Layout (Atom V R.m)) :
    (body R g o)ᵀ = body R g o := by
  simp only [body,transpose_sub,transpose_smul,diagonal_transpose,Sew.flow,home,Sew.bridge,
    transpose_add,transpose_sum,hop_T]

theorem fixed (R : Trial ρ₀) (g : E → V × V) (o : Layout (Atom V R.m)) (i j : Space R V)
    (n : numberQ i ≠ numberQ j) : body R g o i j = 0 := by
  have b : i ≠ j := fun e => n (by rw [e])
  simp [body,Sew.flow,home,Sew.bridge,Matrix.sum_apply,hop_zero o _ _ n,b]

def ρ (R : Trial ρ₀) (g : E → V × V) := kernel (body R g (seq _)) R.time

theorem rho_sym (R : Trial ρ₀) (g : E → V × V) (i j : Space R V) :
    ρ R g i j = ρ R g j i := by
  have b := symmetry R g (seq _)
  have k : (ρ R g)ᵀ = ρ R g := by
    rw [ρ,kernel_by b (complete b),transpose_mul,transpose_mul,diagonal_transpose,
      transpose_transpose,Matrix.mul_assoc]
  exact congrArg (fun M => M j i) k

theorem rho_fixed (R : Trial ρ₀) (g : E → V × V) {i j : Space R V} (h : ρ R g i j ≠ 0) :
    numberQ i = numberQ j := by
  by_contra n
  exact h (kernel_block (symmetry R g _) (fixed R g _) _ _ _ n)

theorem read_eq (R : Trial ρ₀) (g : E → V × V) (z : V → Sew.Tag) :
    Sew.read R g z = ∑ i, ∑ j, Sew.pad R z i j * (ρ R g j i : ℂ) := by
  rw [Sew.read,Product.spectral_heat (symmetry R g _)]
  simp only [trace,diag_apply,Matrix.mul_apply,complexify,map_apply,ρ]

end Marks
end HH
