module

public import Holstein.PeriodBody
public import Holstein.UncutCorner

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {m K N : ℕ} [NeZero N] {n : ℤ}


theorem plus (x y : ℝ) (n : ℤ) :
    wave (x+y) n = wave x n * wave y n := by
  rw [wave,wave,wave,← Complex.exp_add,Complex.ofReal_add]
  congr 1;ring

theorem nat_mul (x : ℝ) (n : ℤ) (k : ℕ) :
    wave (x*k) n = wave x n ^ k := by
  rw [wave,wave,← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
  congr 1;ring

theorem full_turn (n : ℤ) : wave π n * wave π n = 1 := by
  rw [← plus,wave,← Complex.exp_int_mul_two_pi_mul_I n]
  congr 1
  push_cast;ring

theorem end_half (n : ℤ) : wave (π/N) n ^ N = wave π n := by
  have p : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [← nat_mul,div_mul_cancel₀ _ p]

theorem short {n : ℤ} (d : n ≠ 0) (v : -(N:ℤ) < n) (u : n < N) :
    wave (π/N) n ≠ 1 := by
  intro e
  obtain ⟨k,h⟩ := Complex.exp_eq_one_iff.mp e
  have y : (n:ℝ) * (π/N) = k * (2*π) := by
    apply Complex.ofReal_injective
    push_cast
    exact mul_right_cancel₀ Complex.I_ne_zero (by rw [mul_assoc (k:ℂ) _ Complex.I];push_cast at h;exact h)
  have p : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have z : (n:ℝ) = k * (2*N) := by
    have t := Real.pi_pos
    field_simp at y
    linarith
  have a : n = k * (2*(N:ℤ)) := by exact_mod_cast z
  rcases lt_trichotomy k 0 with r|r|r
  · nlinarith [show 0 < (N:ℤ) by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)]
  · simp [r,d] at a
  nlinarith [show 0 < (N:ℤ) by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)]

end Period
end HH
