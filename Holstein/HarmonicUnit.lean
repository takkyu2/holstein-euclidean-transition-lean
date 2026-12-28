module

public import Holstein.Harmonic

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {m K N : ℕ} [NeZero N] {n : ℤ}

def coeff (R : Trial ρ₀) (n : ℤ) := ∑ a, ticket R a n

def localD (R : Trial ρ₀) := sectionOp (bareMean (Fin R.m)) R.K

theorem coeff_zero (R : Trial ρ₀) : coeff R 0 = 1 := by
  cases ρ₀
  case some b =>
    ext i j
    let z (a : Color) := ticket R a 0 i j
    have s : (∑ a, z a) = z .cp + (z .cm + z .sc) := by
      change ∑ a ∈ ({.cp,.cm,.sc} : Finset Color), z a = _
      simp
    rw [coeff,Matrix.sum_apply]
    change (∑ a, z a) = _
    rw [s]
    simp only [z,ticket_zero,diagonal_apply,Matrix.one_apply]
    split
    · simp [portionZ,bill,partMask]
      ring
    simp
  ext i j
  apply Complex.ofReal_injective
  simpa [coeff,ticket,bill,Matrix.sum_apply,complexify,Matrix.one_apply,apply_ite Complex.ofReal] using
    zeros R i j

theorem coeff_off (R : Trial ρ₀) (p : n ≠ 0) :
    coeff R n = sectionOp (bareBand (Fin R.m) R.D.s.2 n) R.K := by
  cases ρ₀
  case some b =>
    have s (z : Color → Op (Basis (Fin R.m) R.K)) :
        (∑ a, z a) = z .cp + (z .cm + z .sc) := by
      change ∑ a ∈ ({.cp,.cm,.sc} : Finset Color), z a = _
      simp
    rw [coeff,s]
    ext i j
    simp [ticket,bill,slice,Port.uncut,singleBare,p,sectionOp]
    ring
  simp only [coeff,ticket,bill,one_smul]
  rw [sum_eq_single_of_mem Color.sc (mem_univ _)]
  · simp [slice,Port.uncut,axialBare,p]
  intro a _ h
  simp [slice,Port.uncut,axialBare,p,h,sectionOp]

theorem first_power {X : Type} [Fintype X] (A : Op (Infinity X)) :
    fullPower A 1 = A := by
  ext i j
  simp [fullPower,Matrix.one_apply,ite_mul]

theorem coeff_neg (R : Trial ρ₀) :
    coeff R (-1) = (quantum R.D.s.2)⁻¹ • localD R := by
  rw [coeff_off R (by decide : (-1:ℤ) ≠ 0)]
  change sectionOp (fullPower (dividePair (Fin R.m) R.D.s.2) 1) R.K = _
  rw [first_power]
  rfl

theorem coeff_pos (R : Trial ρ₀) :
    coeff R 1 = (quantum R.D.s.2)⁻¹ • (localD R)ᵀ := by
  rw [coeff_off R (by decide : (1:ℤ) ≠ 0)]
  change sectionOp (fullPower (dividePair (Fin R.m) R.D.s.2) 1)ᵀ R.K = _
  rw [first_power]
  rfl

end Period
end HH
