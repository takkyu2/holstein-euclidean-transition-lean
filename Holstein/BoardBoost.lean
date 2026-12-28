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


theorem factor_bounds {v : V} (c : (M.rowSet v).card ≤ 6) (b : Bool) :
    ‖M.factor S z v b‖ ≤ 64 ∧ ‖M.factor S z v b - 1‖ ≤ 64*(ε*limit S.D) := by
  have h := mul_nonneg u.pos.le (limit_pos S.D).le
  cases b
  · simp only [factor,Bool.false_eq_true,↓reduceIte,norm_one,sub_self,norm_zero]
    exact ⟨by norm_num,mul_nonneg (by norm_num) h⟩
  exact six h u.tiny (correction_close u n a) c

theorem double_factor {v : V} (c : (M.rowSet v).card ≤ 6) (b d : Bool) :
    ‖conj (M.factor S z v b) * M.factor S z v d - 1‖ ≤ 4160 * (ε*limit S.D) := by
  have r := M.factor_bounds S z u n a c b
  have p := M.factor_bounds S z u n a c d
  have f (x : ℂ) : ‖conj x - 1‖ = ‖x-1‖ := by
    rw [← Complex.norm_conj (x-1),map_sub,map_one]
  refine (two_errors ..).trans ?_
  rw [Complex.norm_conj,f]
  refine (add_le_add (mul_le_mul r.1 p.2 (norm_nonneg _) (by norm_num)) r.2).trans ?_
  exact le_of_eq (by ring)

end Shard.Board
end HH
