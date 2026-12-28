module

public import Holstein.BoardBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard.Board

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (M : Board V E)
    (b : Bool) (I A : Finset V)
variable (B : Finset V)
variable (S : Trial ρ₀) (z : V → Sew.Tag)


theorem fee_bound (D : Book ρ₀) (c : M.Small b I) :
    ‖M.standardFee b I A B D z‖ + 2 ≤ limit D := by
  have p : 0 ≤ budget D := zero_le_one.trans (budget_ge D)
  rw [standardFee,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  apply exp_bound
  refine (add_le_add (add_le_add (M.inner_bound b I _ D c.edges)
    (M.inner_bound b I _ D c.edges)) (sum_le_sum (g:=fun _ => (128:ℝ) * budget D) ?_)).trans ?_
  · intro i _
    have d := M.repeat_bound b I A B c i
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (cost_bound ..)) d.1 |>.trans
      (mul_le_mul_of_nonneg_right d.2 p)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
  have q := mul_le_mul_of_nonneg_right (show ((M.wires b I).card : ℝ) ≤ 128 by
    exact_mod_cast c.ports.trans (by decide : (48:ℕ) ≤ 128)) (show 0 ≤ 128 * budget D by positivity)
  linarith only [q,p]

theorem bound (c : M.Small b I) {ε : ℝ} (u : Accurate S ε)
    (n : Neat M.g) (a : Within (radius S.D) z) : ‖M.duo b I A B S z‖ ≤ limit S.D := by
  have d := M.close b I A B S z c u n a
  have e := M.fee_bound b I A B z S.D c
  linarith only [norm_le_norm_sub_add (M.duo b I A B S z) (M.standardFee b I A B S.D z),
    d,e,u.le_one]

theorem product_bound (c : ∀ i, M.Small b {i}) {ε : ℝ} (u : Accurate S ε)
    (n : Neat M.g) (a : Within (radius S.D) z) :
    ‖∏ i ∈ I, M.duo b {i} A B S z‖ ≤ limit S.D ^ I.card := by
  rw [← prod_const (s:=I)]
  exact (Finset.norm_prod_le ..).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    fun i _ => M.bound b {i} A B S z (c i) u n a)

end Shard.Board
end HH
