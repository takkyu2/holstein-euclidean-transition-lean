module

public import Holstein.BoardBoost
public import Holstein.BoardBackground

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


def charge (D : Book ρ₀) := 4160 * limit D ^ 2 + 1

omit u n a in
theorem charge_pos (D : Book ρ₀) : 0 < charge D := by unfold charge;positivity

include q in
theorem switch {v : V} (i : v ∈ R) (c : (M.rowSet v).card ≤ 6) (b d : Bool) :
    ‖M.element A S z v b d - M.standardFee false {v} A A S.D z‖ ≤ ε * charge S.D := by
  let W := M.duo false {v} (pick A v b) (pick A v d) S z
  let x := conj (M.factor S z v b) * M.factor S z v d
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
  refine (add_le_add (mul_le_mul (M.double_factor S z u n a c b d) p (norm_nonneg _)
    (mul_nonneg (by norm_num) (mul_nonneg u.pos.le (limit_pos _).le))) r).trans ?_
  unfold charge
  exact le_of_eq (by ring)

end Shard.Board
end HH
