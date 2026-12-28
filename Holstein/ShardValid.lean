module

public import Holstein.ShardDyad

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] {g : E → V × V}
    {S : Trial ρ₀} {z : V → Sew.Tag} {ε : ℝ}
    (u : Accurate S ε) (n : Neat g) (a : Within (radius S.D) z)
include u n a


theorem lower (i : E) : 1/2 ≤ ‖correction g S z i‖ := by
  have h := norm_sub_norm_le (1:ℂ) (correction g S z i)
  rw [norm_one,norm_sub_rev] at h
  linarith only [h,(correction_close u n a i).trans u.tiny]

theorem valid : Valid g S z := by
  intro i e
  have h := lower u n a i
  rw [correction,e,zero_mul,norm_zero] at h
  norm_num at h

theorem inverse (i : E) : ‖(dyad g S z i)⁻¹‖ ≤ 2 * limit S.D := by
  have d : (dyad g S z i)⁻¹ * correction g S z i = (exp (-basic g S.D z i) : ℝ) := by
    rw [correction,← mul_assoc,inv_mul_cancel₀ (valid u n a i),one_mul]
  have y := basic_bound g S.D z i
  rw [← d,norm_mul] at y
  linarith only [y,mul_le_mul_of_nonneg_left (lower u n a i) (norm_nonneg ((dyad g S z i)⁻¹))]

theorem tax_bound (A : Finset V) (i : E) : ‖tax g A S z i‖ ≤ 2 * limit S.D := by
  unfold tax
  split
  · exact (basic_bound g _ _ _).trans (by linarith [ge_one S.D])
  exact inverse u n a i

theorem taxes (A : Finset V) (Y : Finset E) :
    ‖∏ i ∈ Y, tax g A S z i‖ ≤ (limit S.D)^(2*Y.card) := by
  rw [pow_mul,← prod_const (s:=Y)]
  refine (Finset.norm_prod_le ..).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
  rw [sq]
  exact (tax_bound u n a A i).trans (mul_le_mul_of_nonneg_right (ge_two S.D) (limit_pos _).le)

end Shard
end HH
