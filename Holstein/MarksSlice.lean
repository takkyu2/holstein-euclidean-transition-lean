module

public import Holstein.MarksGrade

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Marks

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period

variable {m K N : ℕ} {W V E : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype E]


variable (R : Trial ρ₀) (a : Color) (n : ℤ) (i j : Basis (Fin R.m) R.K)

theorem deltaQ (h : Period.slice R a n i j ≠ 0) :
    total i - total j = 2 * n := by
  by_cases e : n = 0
  · by_cases t : i = j
    · simp [t,e]
    cases ρ₀ <;> simp [Period.slice,sectionOp,Port.uncut,axialBare,singleBare,e,
      axialFull,number_inj.eq_iff,t] at h
  have b : bareBand (Fin R.m) R.D.s.2 n (number i) (number j) ≠ 0 := by
    intro c
    apply h
    cases ρ₀ <;> cases a <;> simp [Period.slice,sectionOp,Port.uncut,axialBare,
      singleBare,e,c]
  dsimp only [bareBand] at b
  split at b
  · next g =>
    have p := power_down (i:=number j) (j:=number i) b
    rw [fullQ_number,fullQ_number,← Int.cast_natCast,Int.natCast_natAbs,
      abs_of_pos g] at p
    linarith
  next g =>
    have p := power_down b
    rw [fullQ_number,fullQ_number,← Int.cast_natCast,Int.natCast_natAbs,
      abs_of_nonpos (le_of_not_gt g),Int.cast_neg] at p
    linarith

theorem reverse (n : ℤ) : (Period.slice R a n)ᵀ = Period.slice R a (-n) := by
  by_cases q : n = 0
  · subst n
    cases ρ₀ <;> simp only [Period.slice,Port.uncut,axialBare,singleBare,neg_zero,↓reduceIte,
      axial_cut,single_cut,diagonal_transpose]
  ext i j
  cases ρ₀ <;> simp only [Period.slice,sectionOp,submatrix_apply,transpose_apply,Port.uncut,
    axialBare,singleBare,q,neg_eq_zero,↓reduceIte,bareBand,Int.natAbs_neg,neg_pos,Matrix.smul_apply]
  all_goals rcases lt_or_gt_of_ne q with u|u <;> cases a <;> simp [u,not_lt_of_ge u.le]

end Marks
end HH
