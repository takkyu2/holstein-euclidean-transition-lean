module

public import Holstein.MarksPack

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Marks

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period

variable {m K N : ℕ} {W V E : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype E]


variable (R : Trial ρ₀) (g : E → V × V) (z : V → Sew.Tag)

theorem real {u : ℝ} (h : RealTilt u z) : conj (Sew.read R g z) = Sew.read R g z := by
  simp only [read_eq,map_sum,map_mul,Complex.conj_ofReal]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  by_cases v : ρ R g j i = 0
  · rw [rho_sym R g i j,v,Complex.ofReal_zero,mul_zero,mul_zero]
  rw [adjoint R z _ _ h,← rho_fixed R g v,sub_self,character,Complex.ofReal_zero,
    mul_zero,Complex.exp_zero,one_mul,rho_sym R g j i]

theorem phase_lock (α : ℝ) : Sew.read R g (rotate α ∘ z) = Sew.read R g z := by
  rw [read_eq,read_eq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases v : ρ R g j i = 0
  · rw [v,Complex.ofReal_zero,mul_zero,mul_zero]
  rw [move,← rho_fixed R g v,sub_self,character,Complex.ofReal_zero,
    mul_zero,Complex.exp_zero,one_mul]

end Marks
end HH
