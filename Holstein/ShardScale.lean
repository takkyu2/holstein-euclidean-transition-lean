module

public import Holstein.BoardTest

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

def background (D : Book ρ₀) := limit D ^ 36

theorem bg_ge (D : Book ρ₀) : 1 ≤ background D := one_le_pow₀ (ge_one _)

theorem two_errors (x y : ℂ) : ‖x*y - 1‖ ≤ ‖x‖ * ‖y-1‖ + ‖x-1‖ := by
  rw [show x*y-1 = x*(y-1)+(x-1) by ring,← norm_mul]
  exact norm_add_le _ _

theorem twice_of_close {x : ℂ} {e : ℝ} (a : ‖x-1‖ ≤ e) (h : e ≤ 1/2) : ‖x‖ ≤ 2 := by
  have y := norm_le_norm_sub_add x 1
  rw [norm_one] at y
  linarith only [y,a,h]

variable {E : Type} [DecidableEq E] {e : ℝ} {f : E → ℂ} {Y : Finset E}

theorem product_error (_p : 0 ≤ e) (h : e ≤ 1/2) (a : ∀ i, ‖f i - 1‖ ≤ e) :
    ‖(∏ i ∈ Y, f i)-1‖ ≤ (2^Y.card - 1)*e := by
  induction Y using Finset.induction_on with
  | empty => simp
  | @insert i W hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ]
    refine (two_errors ..).trans ((add_le_add
      (mul_le_mul (twice_of_close (a i) h) ih (norm_nonneg _) (by norm_num)) (a i)).trans ?_)
    exact le_of_eq (by ring)

theorem six (p : 0 ≤ e) (h : e ≤ 1/2) (a : ∀ i, ‖f i - 1‖ ≤ e) (c : Y.card ≤ 6) :
    ‖∏ i ∈ Y, f i‖ ≤ 64 ∧ ‖(∏ i ∈ Y, f i)-1‖ ≤ 64*e := by
  have d : (2:ℝ)^Y.card ≤ 64 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) c).trans (by norm_num)
  refine ⟨?_,(product_error p h a).trans (mul_le_mul_of_nonneg_right (by linarith only [d]) p)⟩
  refine (Finset.norm_prod_le ..).trans ?_
  exact (Finset.prod_le_prod₀ (g:=fun _ => (2:ℝ)) (fun _ _ => norm_nonneg _)
    (fun i _ => twice_of_close (a i) h)).trans (by simpa using d)

end Shard
end HH
