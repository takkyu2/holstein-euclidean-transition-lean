module

public import Holstein.UnionSum

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Z8

open Word Matrix Heat Flow
variable {d m L K : ℕ} [NeZero m] [NeZero L] {β t μ c k u : ℝ}
    {M : Op (Site (Index d m L))}

theorem aggregate {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (f : I → I → ℝ) (h : 2 ≤ size I) {b : ℝ} (p : 0 ≤ b) (a : ∀ i, 0 ≤ f i i)
    (w : ∀ i j, i ≠ j → b ≤ f i j) :
    b/2 ≤ avg fun i => avg fun j => f i j := by
  refine (avg_const (I:=I) _).symm.trans_le (avg_le fun i => ?_)
  rw [avg,le_div_iff₀ (size_pos _)]
  have r := sum_le_sum (s:=univ.erase i) (fun j hj => w i j (mem_erase.mp hj).1.symm)
  have z := card_erase_of_mem (mem_univ i)
  rw [sum_const,nsmul_eq_mul,z,Nat.cast_sub (card_pos.mpr (univ_nonempty (α:=I))),
    Nat.cast_one,card_univ] at r
  rw [← add_sum_erase _ _ (mem_univ i)]
  unfold size at h ⊢
  nlinarith only [r,a i,h,p]

omit [NeZero L] in
theorem count_cells (l : 3 ≤ L) (a : 1 ≤ d) : 2 ≤ size (Box d L) := by
  simp only [size,Box,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have b : 2 ≤ (L:ℝ) := by exact_mod_cast (show 2 ≤ L by omega)
  exact b.trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ (L:ℝ)) a)

end Z8
end HH
