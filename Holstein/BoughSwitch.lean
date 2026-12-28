module

public import Holstein.BoughRight
public import Holstein.BoardAccuracy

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


omit u n a in
theorem double_weight {x y : ℂ} (v : ‖x‖ ≤ 64 ∧ ‖x-1‖ ≤ 64*(ε*limit S.D))
    (w : ‖y‖ ≤ 64 ∧ ‖y-1‖ ≤ 64*(ε*limit S.D)) :
    ‖conj x * y - 1‖ ≤ 4160 * (ε*limit S.D) := by
  have f (x : ℂ) : ‖conj x - 1‖ = ‖x-1‖ := by
    rw [← Complex.norm_conj (x-1),map_sub,map_one]
  refine (two_errors ..).trans ?_
  rw [Complex.norm_conj,f]
  refine (add_le_add (mul_le_mul v.1 w.2 (norm_nonneg _) (by norm_num)) v.2).trans ?_
  exact le_of_eq (by ring)

include q in
theorem switch_weight (w : V → Bool → ℂ) {v : V} (i : v ∈ R) (c : ∀ b, ‖w v b‖ ≤ 64 ∧ ‖w v b - 1‖ ≤ 64*(ε*limit S.D)) (b d : Bool) :
    ‖M.localPair A S z w v b d - M.standardFee false {v} A A S.D z‖ ≤ ε * charge S.D := by
  let W := M.duo false {v} (pick A v b) (pick A v d) S z
  let x := conj (w v b) * w v d
  let H := M.standardFee false {v} A A S.D z
  have p : ‖W‖ ≤ limit S.D := M.bound false _ _ _ S z (q.small _ v) u n a
  have r : ‖W-H‖ ≤ ε := by
    have j := M.close false _ (pick A v b) (pick A v d) S z (q.small _ v) u n a
    rw [M.equal_fee false _ _ _ z S.D (M.stable_pick A q i b) (M.stable_pick A q i d)] at j
    exact j
  change ‖x*W-H‖ ≤ _
  rw [show x*W-H = (x-1)*W+(W-H) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul]
  refine (add_le_add (mul_le_mul (double_weight S (c b) (c d)) p (norm_nonneg _)
    (mul_nonneg (by norm_num) (mul_nonneg u.pos.le (limit_pos _).le))) r).trans ?_
  unfold charge
  exact le_of_eq (by ring)

end Shard.Board
end HH
