module

public import Holstein.BoughSlot
public import Holstein.BoughTest

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Bough

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard
variable {ρ₀ : Option Bool}
variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)
variable (S : Trial ρ₀) (z : V → Sew.Tag) (q : E → ℂ) {U W : Finset E}
variable [Fintype E] {B : Finset V} (x : E → ℝ)

variable {g z S} {ε : ℝ} (u : Accurate S ε) (n : Neat g) (a : Within (radius S.D) z)
include u n a

theorem factor (k : ∀ D, (touch g D).card ≤ 6*D.card) (v : V) (b : Bool) :
    ‖step g A S z v b‖ ≤ 64 ∧ ‖step g A S z v b - 1‖ ≤ 64*(ε*limit S.D) := by
  have h := mul_nonneg u.pos.le (limit_pos S.D).le
  cases b
  · simp only [step,Bool.false_eq_true,ite_false,norm_one,sub_self,norm_zero]
    exact ⟨by norm_num,mul_nonneg (by norm_num) h⟩
  have f : (slot g A v).card ≤ 6 :=
    (card_le_card sdiff_subset).trans ((k _).trans (by simp))
  exact six h u.tiny (correction_close u n a) f

theorem tax (t : E → ℂ) (b : ∀ i, ‖t i‖ ≤ limit S.D) :
    ‖∏ i ∈ Y, fee g A S z t i‖ ≤ limit S.D ^ (2*Y.card) := by
  rw [pow_mul,← prod_const (s:=Y)]
  refine (Finset.norm_prod_le ..).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
  rw [sq]
  refine le_trans (b:=2*limit S.D) ?_
    (mul_le_mul_of_nonneg_right (ge_two _) (limit_pos _).le)
  unfold fee
  split
  · exact (b i).trans (by linarith only [ge_one S.D])
  exact Shard.inverse u n a i

end Bough
end HH
