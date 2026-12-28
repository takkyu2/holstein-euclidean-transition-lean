module

public import Holstein.MaskAverage

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {m K N : ℕ} [NeZero N] {n : ℤ}

def character (θ : ℝ) (n : ℤ) := wave θ (-n)

theorem harmonic (R : Trial ρ₀) (s : 2*(R.m+1) < N) (h : n ∈ modes R.m) (z : n ∈ modes 1)
    (a : Color) (i j : Basis (Fin R.m) R.K) :
    ∑ v : Tri.Dial N, character (Tri.arg v) n * mark R a (Tri.arg v) i j =
      (2*N:ℂ) * complexify (slice R a n) i j := by
  have y (b : ℝ) (k : ℤ) : character b n * wave b k = wave b (k-n) := by
    rw [character,wave,wave,wave,← Complex.exp_add ]
    congr 1
    push_cast
    ring
  have t (k : ℤ) (p : k ∈ modes R.m) : k-n ∈ modes (R.m+1) := by
    simp only [modes,mem_Icc] at *
    constructor <;> omega
  simp only [mark,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,← mul_assoc,y]
  rw [sum_comm]
  simp_rw [← sum_mul]
  rw [sum_eq_single_of_mem n h]
  · rw [dial_sum _ s (t n h),ite_eq_left (sub_self _)]
  intro k f e
  rw [dial_sum _ s (t k f),ite_eq_right (sub_ne_zero.mpr e),zero_mul]

theorem select_mode (R : Trial ρ₀) (s : 2*(R.m+1) < N) (h : n ∈ modes R.m) (z : n ∈ modes 1)
    (u : ℝ) (i j : Basis (Fin R.m) R.K) :
    (∑ x : Tri.Spin N, character (Tri.arg x.2) n *
      ((chip R N u x.1:ℂ) * entry R u x i j)) =
      (exp (u * (total i / R.m)) : ℂ) *
        ∑ a, complexify (ticket R a n) i j := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun a _ => ?_).trans (Finset.mul_sum _ _ _).symm
  simp only [peel_chip,Complex.ofReal_mul,entry,mul_assoc,unweight,
    mul_left_comm (character ..),← Finset.mul_sum,harmonic R s h z,ticket,complexify,map_apply,
    Matrix.smul_apply,smul_eq_mul]
  have y : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

end Period
end HH
