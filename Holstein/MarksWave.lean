module

public import Holstein.MarksSlice

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Marks

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period

variable {m K N : ℕ} {W V E : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype E]
variable (R : Trial ρ₀) (a : Color) (θ : ℝ) (i j : Basis (Fin R.m) R.K)


theorem reflect_wave (n : ℤ) : conj (wave θ n) = wave θ (-n) := by
  rw [wave,wave,← Complex.exp_conj]
  simp

theorem mark_star : conj (mark R a θ i j) = mark R a θ j i := by
  simp only [Period.mark,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,
    reflect_wave,complexify,map_apply,Complex.conj_ofReal]
  refine sum_bij' (fun n _ => -n) (fun n _ => -n) ?_ ?_ ?_ ?_ ?_
  · simp only [modes,mem_Icc];intro n h;omega
  · simp only [modes,mem_Icc];intro n h;omega
  · simp
  · simp
  intro n _
  rw [← reverse R a n,transpose_apply]

def phase (α : ℝ) (x : ℝ) := Complex.exp ((α:ℂ) * Complex.I/2*x)

theorem turn_mark (α : ℝ) : mark R a (θ+α) i j =
    phase α (total i - total j) * mark R a θ i j := by
  simp only [Period.mark,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,plus,
    complexify,Matrix.map_apply]
  refine sum_congr rfl fun n _ => ?_
  by_cases e : Period.slice R a n i j = 0
  · simp [e]
  have q : phase α (total i - total j) = wave α n := by
    rw [deltaQ R a n _ _ e,phase,wave]
    push_cast
    congr 1;ring
  rw [q];ring

end Marks
end HH
