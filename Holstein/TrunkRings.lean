module

public import Holstein.TrunkCirculation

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
variable [NeZero L] {i j : Fin d} {F : Glow.Field d L} {q : Loop.Tile d L ℤ}

theorem outer_space (h : n < m) : 4*outer n ≤ outer m := by
  rw [outer,outer,show (4:ℕ) = 2^2 from rfl,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem outer_pos (n : ℕ) : 0 < outer n := by unfold outer;positivity

omit [NeZero L] in
theorem annuli_apart (z : Sites d L) (t : n < m) :
    Disjoint (annulus z (outer n)) (annulus z (outer m)) := by
  rw [disjoint_left]
  intro x h g
  have y := (in_ring.mp h).2
  have a := (in_ring.mp g).1
  have := outer_space t
  have := outer_pos m
  omega

theorem ring_in (a : z ∈ A) (h : diam A ≤ outer n) (j : n+1 < jump D) :
    annulus z (outer n) ⊆ ringSet A D := by
  intro x u
  obtain ⟨l,r⟩ := in_ring.mp u
  have k := outer_space (m:=n+1) (Nat.lt_succ_self n)
  have w := jump_gt.mp j
  rw [Loop.reverse] at l r
  refine mem_sdiff.mpr ⟨halo_iff.mpr ⟨z,a,by omega⟩,fun e => ?_⟩
  obtain ⟨y,v,p⟩ := halo_iff.mp e
  have t := dist_le a v
  have o := Loop.triangle z y x
  omega

omit [NeZero L] in
theorem rings_disjoint (z : Sites d L) (n t : ℕ) :
    (↑(range t) : Set ℕ).PairwiseDisjoint (fun i => annulus z (outer (n+i))) := by
  intro i _ j _ e
  rcases lt_or_gt_of_ne e with h|h
  · exact annuli_apart _ (by omega : n+i < n+j)
  exact (annuli_apart _ (by omega : n+j < n+i)).symm

end Trunk
end HH
