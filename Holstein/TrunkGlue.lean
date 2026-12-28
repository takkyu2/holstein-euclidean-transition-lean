module

public import Holstein.TrunkJump

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r s D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable [NeZero L]

def combine (r s j : ℕ) := max (max r s) (j+j/2) + 64

theorem link_size (r s D : ℕ) :
    dimBox r + D + dimBox s ≤ dimBox (combine r s (jump D)) := by
  let m := combine r s (jump D)
  have a : 4*dimBox r ≤ dimBox m := by
    rw [show 4*dimBox r=2^(2+780*r) by rw [pow_add];rfl]
    exact Nat.pow_le_pow_right (by decide) (by unfold m combine;omega)
  have c : 4*dimBox s ≤ dimBox m := by
    rw [show 4*dimBox s=2^(2+780*s) by rw [pow_add];rfl]
    exact Nat.pow_le_pow_right (by decide) (by unfold m combine;omega)
  have f : 16*outer (jump D) ≤ dimBox m := by
    rw [show 16*outer (jump D)=2^(4+1024*jump D) by rw [pow_add];rfl]
    exact Nat.pow_le_pow_right (by decide) (by unfold m combine;omega)
  have := jump_ok D
  change _ ≤ dimBox m
  omega

theorem link_pay (r s j : ℕ) :
    4*combine r s j + 2*j ≤ 4*r + 4*s + 272 + 8*(j-r-1) + 8*(j-s-1) := by
  unfold combine
  omega

theorem merge_fit (u : Fits b μ A r) (v : Fits b μ B s) (t : Disjoint A B) (i : x ∈ A)
    (j : y ∈ B) : Fits b μ (A ∪ B) (combine r s (jump (sep x y))) := by
  obtain ⟨ha,p,hp,pa⟩ := u
  obtain ⟨hb,q,hq,pb⟩ := v
  refine ⟨?_,max p q+1,?_,by unfold combine;omega⟩
  · have z := link_size r s (sep x y)
    have e (a : Sites d L) (ea : a ∈ A) (c : Sites d L) (ec : c ∈ B) :
        sep a c ≤ dimBox (combine r s (jump (sep x y))) := by
      have h := Loop.triangle a x c
      have f := Loop.triangle x y c
      have m := ha _ ea _ i
      have n := hb _ j _ ec
      omega
    intro a a' c c'
    rcases mem_union.mp a' with k|k <;> rcases mem_union.mp c' with l|l
    · exact (ha _ k _ l).trans (by omega)
    · exact e a k c l
    · rw [Loop.reverse];exact e c l a k
    exact (hb _ k _ l).trans (by omega)
  rw [mass_join _ t,pow_succ,mul_two]
  exact Nat.add_le_add (hp.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
    (hq.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

end Trunk
end HH
