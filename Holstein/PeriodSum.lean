module

public import Holstein.PeriodFourier

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {m K N : ℕ} [NeZero N] {n : ℤ}


theorem dial_sum (m : ℕ) (s : 2*m < N) (h : n ∈ modes m) :
    ∑ i : Tri.Dial N, wave (Tri.arg i) n = if n = 0 then (2*N:ℂ) else 0 := by
  by_cases d : n=0
  · simp [d,wave,Tri.Dial]
  have a : wave (π/N) n ≠ 1 := by
    simp only [modes,mem_Icc] at h
    exact short d (by omega) (by omega)
  have b (i : Fin N) (p : Bool) :
      wave (Tri.arg (p,i)) n = wave (π/N) n ^ i.val * (if p then wave π n else 1) := by
    rw [Tri.arg,show π*i.val/N = π/N*i.val by ring,plus,nat_mul]
    cases p <;> simp [wave]
  rw [ite_eq_right d,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [b,↓reduceIte,Bool.false_eq_true,mul_one,← Finset.sum_mul,Fin.sum_univ_eq_sum_range]
  apply mul_right_cancel₀ (sub_ne_zero.mpr a)
  rw [zero_mul,add_mul,mul_right_comm _ (wave π n),geom_sum_mul,end_half]
  linear_combination full_turn n

end Period
end HH
