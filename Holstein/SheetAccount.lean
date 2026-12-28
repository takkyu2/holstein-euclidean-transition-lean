module

public import Holstein.SheetPacket

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] [NeZero N] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} [NeZero S.m] {v : ℝ}
open Bundle Join Replica Needle Product


omit [NeZero N] in
theorem one_score (p : Panel d N L a S v) (q : Roads d L → ℂ) (x : Config d N L) :
    (tray S (v / slope S.D) x:ℂ) * Bend.entry S (streets d L) q (styleU S.D v ∘ x) =
      (Z S d L v : ℂ) * ((fee S v x / Z S d L v:ℝ) : ℂ) * marks S x v q univ := by
  have e : (∑ i, Shard.basic (streets d L) S.D (styleU S.D v ∘ x) i) = totalW S.D x :=
    sum_congr rfl fun i _ => Shard.toll _ _ _ _ _
  rw [← Complex.ofReal_mul,mul_div_cancel₀ _ (show Z S d L v ≠ 0 from (part_pos ..).ne'),
    marks,full_entry _ _ _ _ (cover _ p.lo),e,mul_comm (Bend.entry ..),← mul_assoc,
    ← Complex.ofReal_mul,fee,mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one]

theorem account (p : Panel d N L a S v) (q : Roads d L → ℂ) :
    Bend.partitionQ S N v q = (Z S d L v : ℂ) * summed S N v q := by
  rw [Bend.partitionQ,summed,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [one_score p q x]
  simp only [packet,← mul_sum,Net.sum_token dust_pos,Net.totalC,recover,mul_assoc]

end Sheet
end HH
