module

public import Holstein.PeriodMask

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {m K N : ℕ} [NeZero N] {n : ℤ}


def style (u : ℂ) (i : Tri.Spin N) : Sew.Tag := ⟨i.1,u,Tri.arg i.2,none⟩

def unitW (R : Trial ρ₀) (N : ℕ) (u : ℝ) (a : Color) :=
  partAt R.D R.m * massAtPeak R.D a * exp (u * zsum (peak R.D a)) / (2*N)

def entry (R : Trial ρ₀) (u : ℂ) (x : Tri.Spin N) :=
  Port.full R.m R.K R.D x.1 u (Tri.arg x.2)

omit [NeZero N] in
theorem unweight (R : Trial ρ₀) (u : ℝ) (a : Color) (θ : ℝ) (i j : Basis (Fin R.m) R.K) (N : ℕ) :
    (unitW R N u a : ℂ) * Port.full R.m R.K R.D a u θ i j =
      (exp (u * (total i / R.m)) : ℂ) / (2*N) * mark R a θ i j := by
  have t : (partAt R.D R.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (part_pos ..).ne'
  have p : (massAtPeak R.D a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (density_pos R.D a).ne'
  rw [← charge_eq R i]
  unfold Port.full filterOp
  rw [Matrix.smul_apply,smul_eq_mul,diagonal_mul]
  change (unitW R N u a : ℂ) * (_ * (Port.multiplier R.D a u (chargeZ R i) * mark R a θ i j)) = _
  simp only [unitW,Port.multiplier,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_exp,
    Complex.ofReal_sub,mul_sub,Complex.exp_sub,Complex.ofReal_natCast,Complex.ofReal_ofNat]
  have b := Complex.exp_ne_zero ((u:ℂ) * (zsum (peak R.D a):ℂ))
  by_cases e : (N : ℂ) = 0
  · simp [e]
  field_simp

theorem one_cell (R : Run) (s : 2*R.m < N) (u : ℝ) (i j : Basis (Fin R.m) R.K) :
    (∑ x : Tri.Spin N, (unitW R N u x.1:ℂ) * entry R u x i j) =
      (exp (u * (total i / R.m)) : ℂ) *
        (1 : COp (Basis (Fin R.m) R.K)) i j := by
  rw [Fintype.sum_prod_type]
  simp only [entry,unweight,← Finset.mul_sum,mark_sum R s,zeros]
  have y : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

end Period
end HH
