module

public import Holstein.Multiplicity

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X]


def grid (X : Type) [Fintype X] :=
  (range (Fintype.card X + 1)).image (fun n : ℕ => (2:ℝ) * n - size X)

omit [DecidableEq X] in
theorem grid_mem (i : GroupState X) : totalZ i ∈ grid X := by
  let A := univ.filter (fun x => i x = true)
  refine mem_image.mpr ⟨A.card,mem_range.mpr (Nat.lt_succ_of_le (card_le_univ A)),?_⟩
  have f (x) : -sign (i x) = (if i x = true then (2:ℝ) else 0) - 1 := by
    cases i x <;> norm_num [sign]
  simp only [totalZ,f,sum_sub_distrib,← sum_filter,sum_const,card_univ,nsmul_eq_mul,mul_one]
  unfold size A
  ring

theorem class_bound [Nonempty X] (p : ℝ × ℝ) :
    ∑ i : GroupState X with (topZ i,totalZ i) = p, exp (-chargeCost i) ≤ 1 := by
  let s := univ.filter (fun i : GroupState X => (topZ i,totalZ i) = p)
  change ∑ i ∈ s, _ ≤ _
  rcases s.eq_empty_or_nonempty with g|⟨i,h⟩
  · simp [g]
  have rel (j) (hj : j ∈ s) : topZ j = topZ i ∧ totalZ j = totalZ i :=
    Prod.mk.inj ((mem_filter.mp hj).2.trans (mem_filter.mp h).2.symm)
  have sub : s ⊆ blockAt X (eig i) (totalZ i) := by
    intro j hj
    exact mem_block.mpr ⟨by rw [eig_top j,(rel j hj).1,← eig_top i],(rel j hj).2⟩
  calc
    _ = ∑ _ ∈ s, exp (-chargeCost i) := sum_congr rfl fun j hj => by
      simp only [chargeCost,(rel j hj).1]
    _ ≤ (blockSize i : ℝ) * exp (-chargeCost i) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (exp_pos _).le
    _ ≤ 1 := multiplicity _

theorem spin_count (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] :
    ∑ i : GroupState X, exp (-chargeCost i) ≤ (size X + 1)^2 := by
  have h (i : GroupState X) (_ : i ∈ univ) : (topZ i,totalZ i) ∈ grid X ×ˢ grid X := by
    obtain ⟨j,_,e,_⟩ := top_certificate i
    exact mem_product.mpr ⟨e ▸ grid_mem j,grid_mem _⟩
  have a : (↑(grid X).card : ℝ) ≤ size X + 1 := by
    unfold size
    have k : (grid X).card ≤ Fintype.card X + 1 := card_image_le.trans (card_range _).le
    exact_mod_cast k
  rw [← sum_fiberwise_of_maps_to (g:=fun i => (topZ i,totalZ i)) h]
  apply (sum_le_sum (fun p _ => class_bound p)).trans
  rw [sum_const,card_product,nsmul_eq_mul,mul_one,Nat.cast_mul,sq]
  exact mul_self_le_mul_self (by positivity) a

end Macro
end HH
