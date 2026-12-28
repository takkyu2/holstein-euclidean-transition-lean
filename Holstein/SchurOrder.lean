module

public import Holstein.SquareBand

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Schur

open Word Matrix Flow Heat

variable {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq I]
    {L : Layer I Y} {D t b : ℝ}

def rate (D : ℝ) := 4*(1+4*D)*D^2

variable (p : Gap L D)
include p

theorem absorb (v : Vec I) (a : v ∘ L.e = 0) : mass v ≤ 2*ev v (diagonal L.E) := by
  rw [mass,ev_diag,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases j : i ∈ Set.range L.e
  · obtain ⟨y,rfl⟩ := j
    have h : v (L.e y) = 0 := congrFun a _
    simp [h]
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [p.high i j])

theorem two_costs (v : Vec Y) (y : Vec I) (t : ℝ) :
    ev y (diagonal L.E) ≤ 2 * ev (y-t • excite L v) (diagonal L.E) +
      4*t^2*D^2*mass v := by
  have q : ev y (diagonal L.E) ≤ 2 * ev (y-t • excite L v) (diagonal L.E) +
      2*t^2*ev (excite L v) (diagonal L.E) := by
    rw [ev_diag,ev_diag,ev_diag,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [mul_nonneg (nonneg p i) (sq_nonneg (y i - 2*t*excite L v i))]
  linarith only [q,mul_le_mul_of_nonneg_left (heat_bound p v) (sq_nonneg t)]

theorem order (v : Vec Y) (y : Vec I) (a : y ∘ L.e = 0)
    (ht : 0 ≤ t) (j : t ≤ 1) (w : (2+8*D)*t ≤ 1) :
    t^2 * ev v (effective L) + t * ev y (diagonal L.E) -
      rate D * t^3 * mass v ≤ ev (spread L.e v+y) (hamAt L t) := by
  rw [complete_square p v y a,rate]
  have d := p.hops.1
  have f := mul_le_mul_of_nonneg_left (absorb p y a) d
  have m := mul_le_mul_of_nonneg_right j (mul_nonneg d (mass_nonneg y))
  have q := mul_le_mul_of_nonneg_left (le_of_abs_le (p.field.expect y)) ht
  have r : ev y L.T + t*ev y (diagonal L.Q) ≤ 4*D*ev y (diagonal L.E) :=
    by linarith only [q,f,m,le_of_abs_le (p.hops.expect y)]
  linarith only [mul_le_mul_of_nonneg_left r ht,
    mul_le_mul_of_nonneg_left (two_costs p v y t)
      (show 0 ≤ (1+4*D)*t by positivity),
    mul_le_mul_of_nonneg_right w (energy_pos p (y-t • excite L v))]

end Schur
end HH
