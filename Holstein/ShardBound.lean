module

public import Holstein.ShardSym
public import Holstein.SewBounded

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

def envelope (p q : Cell.Spin) (c : ℝ) :=
  |c| * (|Δ * (1-p.1*q.1)| + |p.2*q.2|)

theorem side_bound (p q : Cell.Spin) (c θ : ℝ) :
    |Bridge.sideEnergy p q c θ| ≤ envelope p q c := by
  rw [Bridge.sideEnergy,abs_mul,envelope]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) (abs_nonneg _)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

def pairBound (D : Book ρ₀) (i : Bool × Color × Color) :=
  envelope (peak D i.2.1).2 (transform i.1 (peak D i.2.2)).1 D.c +
  envelope (peak D i.2.1).1 (transform i.1 (peak D i.2.2)).2 D.c

def budget (D : Book ρ₀) := 1 + ∑ i, |pairBound D i|

theorem budget_ge (D : Book ρ₀) : 1 ≤ budget D :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

theorem cost_bound (D : Book ρ₀) (b : Bool) (x y : Sew.Tag) :
    |Replica.gain D b x y| ≤ budget D := by
  have d : pairBound D (b,x.color,y.color) ≤ budget D := by
    exact (le_abs_self _).trans ((single_le_sum (f:=fun i => |pairBound D i|)
      (fun _ _ => abs_nonneg _) (mem_univ _)).trans (le_add_of_nonneg_left zero_le_one))
  exact (abs_add_le _ _).trans ((add_le_add (side_bound ..) (side_bound ..)).trans d)

def limit (D : Book ρ₀) := exp (50000 * budget D) + 2

theorem ge_two (D : Book ρ₀) : 2 ≤ limit D :=
  le_add_of_nonneg_left (exp_pos _).le
theorem ge_one (D : Book ρ₀) : 1 ≤ limit D := (by norm_num : (1:ℝ) ≤ 2).trans (ge_two D)
theorem limit_pos (D : Book ρ₀) : 0 < limit D := zero_lt_one.trans_le (ge_one D)
theorem exp_bound (D : Book ρ₀) {t : ℝ} (a : t ≤ 50000 * budget D) :
    exp t + 2 ≤ limit D := add_le_add_left (exp_le_exp.mpr a) _

end Shard
end HH
