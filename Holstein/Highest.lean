module

public import Holstein.Ladder

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X]


def blockAt (X : Type) [Fintype X] [DecidableEq X] (d z : ℝ) : Finset (GroupState X) :=
  univ.filter (fun i => eig i = d ∧ totalZ i = z)

def blockSize (i : GroupState X) := (blockAt X (eig i) (totalZ i)).card

@[simp] theorem mem_block {i : GroupState X} {d z : ℝ} :
    i ∈ blockAt X d z ↔ eig i = d ∧ totalZ i = z := by simp [blockAt]

theorem block_pos (i : GroupState X) : 0 < blockSize i :=
  card_pos.mpr ⟨i,by simp⟩

theorem next_size (i : GroupState X) (h : 0 < rSq i) :
    blockSize i = (blockAt X (eig i) (totalZ i+2)).card := by
  let A := blockAt X (eig i) (totalZ i)
  let B := blockAt X (eig i) (totalZ i+2)
  have c (j) (hj : j ∈ A) : ∑ k ∈ B, (ladder X k j)^2 = rSq i := by
    obtain ⟨a,b⟩ := mem_block.mp hj
    rw [show rSq i = rSq j by simp only [rSq,a,b],← sum_column]
    apply sum_subset (subset_univ _)
    intro k _ g
    have v : ladder X k j = 0 := by
      by_contra w
      have q := ladder_entry w
      exact g (mem_block.mpr ⟨q.1.trans a,by rw [q.2,b]⟩)
    simp [v]
  have r (k) (hk : k ∈ B) : ∑ j ∈ A, (ladder X k j)^2 = rSq i := by
    obtain ⟨a,b⟩ := mem_block.mp hk
    rw [show rSq i = lSq k by simp only [rSq,lSq,a,b]; ring,← sum_row]
    apply sum_subset (subset_univ _)
    intro j _ g
    have v : ladder X k j = 0 := by
      by_contra w
      have q := ladder_entry w
      exact g (mem_block.mpr ⟨q.1.symm.trans a,by linarith [q.2]⟩)
    simp [v]
  have f := calc
    (A.card : ℝ) * rSq i = ∑ _j ∈ A, rSq i := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ j ∈ A, ∑ k ∈ B, (ladder X k j)^2 := (sum_congr rfl c).symm
    _ = ∑ _k ∈ B, rSq i := by rw [sum_comm]; exact sum_congr rfl r
    _ = B.card * rSq i := by rw [sum_const,nsmul_eq_mul]
  exact Nat.cast_injective (mul_right_cancel₀ h.ne' f)

theorem highest (i : GroupState X) :
    ∃ j : GroupState X, eig j = eig i ∧ blockSize i ≤ blockSize j ∧ rSq j = 0 := by
  let s := univ.filter (fun j : GroupState X => eig j = eig i ∧ blockSize i ≤ blockSize j)
  have e : i ∈ s := by simp [s]
  obtain ⟨j,hj,u⟩ := exists_max_image s totalZ ⟨_,e⟩
  obtain ⟨_,a,b⟩ := mem_filter.mp hj
  refine ⟨j,a,b,?_⟩
  by_contra z
  have w := next_size j (lt_of_le_of_ne (r_nonneg j) (Ne.symm z))
  obtain ⟨k,hk⟩ := card_pos.mp ((block_pos j).trans_eq w)
  obtain ⟨g,f⟩ := mem_block.mp hk
  have y : blockSize k = blockSize j := by rw [w,blockSize,g,f]
  have v := u k (mem_filter.mpr ⟨mem_univ _,g.trans a,y.symm ▸ b⟩)
  linarith

def topZ (i : GroupState X) := √(eig i + 1) - 1

theorem top_certificate (i : GroupState X) :
    ∃ j : GroupState X, eig j = eig i ∧ totalZ j = topZ i ∧ blockSize i ≤ blockSize j ∧
      eig i = topZ i ^ 2 + 2 * topZ i ∧ 0 ≤ topZ i := by
  obtain ⟨j,a,b,r⟩ := highest i
  have l := l_nonneg j
  unfold lSq at l
  unfold rSq at r
  have n : 0 ≤ totalZ j := by linarith
  have v : eig i + 1 = (totalZ j + 1)^2 := by linarith
  have f : totalZ j = topZ i := by
    rw [topZ,v,sqrt_sq (by linarith)]; ring
  exact ⟨j,a,f,b,by rw [← f];linarith,by rwa [← f]⟩

theorem eig_top (i : GroupState X) : eig i = topZ i ^ 2 + 2 * topZ i :=
  (top_certificate i).choose_spec.2.2.2.1

theorem covers (i : GroupState X) : |totalZ i| ≤ topZ i := by
  have a := (top_certificate i).choose_spec.2.2.2.2
  have l := l_nonneg i
  have r := r_nonneg i
  unfold rSq at r
  unfold lSq at l
  rw [abs_le]
  constructor
  · by_contra! g
    nlinarith [eig_top i]
  · by_contra! g
    nlinarith [eig_top i]

omit [DecidableEq X] in
theorem z_bound (i : GroupState X) : |totalZ i| ≤ size X := by
  rw [totalZ]
  apply (abs_sum_le_sum_abs ..).trans
  simp [size]

theorem top_bound (i : GroupState X) : topZ i ≤ size X := by
  obtain ⟨j,_,e,_⟩ := top_certificate i
  rw [← e]
  exact (le_abs_self _).trans (z_bound _)

end Macro
end HH
