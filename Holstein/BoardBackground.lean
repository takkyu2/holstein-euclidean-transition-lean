module

public import Holstein.ShardScale

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard.Board

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (M : Board V E)
    (A : Finset V) {R T U : Finset V} (S : Trial ρ₀) (z : V → Sew.Tag)
variable {ε : ℝ} (u : Accurate S ε) (n : Neat M.g) (a : Within (radius S.D) z)
    (q : M.Good R) (t : 0 < S.t) {C : Finset V} (size : M.Y.card ≤ 6*C.card)
include u n a


include q size t in
theorem first_norm : ‖Fold.pairTrace (M.fixed A S z) (M.fixed A S z)‖ ≤
    background S.D ^ C.card := by
  rw [fixed,pair_scale,pair _ _ _ _ _ _ t,many,norm_mul,norm_mul,starRingEnd_self_apply,
    Complex.norm_conj,background,← pow_mul]
  have y := taxes u n a A M.Y
  refine (mul_le_mul (mul_self_le_mul_self (norm_nonneg _) y)
    (M.product_bound true M.centers A A S z (q.small true) u n a) (norm_nonneg _)
    (mul_self_nonneg _)).trans ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (ge_one _) (by have := M.center_count;omega)

include q size in
theorem last_norm : ‖M.backdrop A S z R‖ ≤ background S.D ^ C.card := by
  rw [backdrop,background,← pow_mul]
  refine (M.product_bound false _ A A S z (q.small false) u n a).trans
    (pow_le_pow_right₀ (ge_one _) ?_)
  have e : (M.centers \ R).card ≤ M.centers.card := card_le_card sdiff_subset
  have := M.center_count
  omega

end Shard.Board
end HH
