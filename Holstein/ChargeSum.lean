module

public import Holstein.ChargeWindow
public import Holstein.OscThermal

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix

variable {d m L K : ℕ} [NeZero m] [NeZero L]

theorem charge_sum (x : Basis (Index d m L) K) :
    (∑ i, staggerCell x i) = size (Box d L)*stagger x := by
  simp only [staggerCell,stagger,sublattice,avg,blockCell,← Finset.sum_div,
    sum_sub_distrib,size,Index,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  have h : 0 < (Fintype.card (Box d L):ℝ) := size_pos _
  have n : 0 < (Fintype.card (Fin m):ℝ) := size_pos _
  field_simp

theorem product_sum (x : Basis (Index d m L) K) :
    (∑ i, ∑ j, chargeProduct m K i j x) = size (Box d L)^2 * (stagger x)^2 := by
  simp only [chargeProduct,← mul_sum,← sum_mul,charge_sum]
  ring

theorem sampled_sum (t β μ : ℝ) :
    (∑ i : Box d L, ∑ j, charged m t β μ i j K) =
      size (Box d L)^2 * sampleAt d m L t β μ K (fun x => stagger x ^2) := by
  simp only [charged,sampleAt,← Finset.sum_div]
  rw [sum_comm]
  simp_rw [show ∀ j : Box d L, (∑ i, ∑ x, chargeProduct m K i j x *
      Word.kernel (HH.ham K (wire d m L) t μ) β x x) =
      ∑ x, ∑ i, chargeProduct m K i j x * Word.kernel (HH.ham K (wire d m L) t μ) β x x from
    fun _ => sum_comm]
  rw [sum_comm,← mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [← Finset.sum_mul,product_sum,mul_assoc]

end Z8
end HH
