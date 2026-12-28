module

public import Holstein.TrunkTree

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

def diam (A : Finset (Sites d L)) := A.sup fun x => A.sup fun y => sep x y
def halo (A : Finset (Sites d L)) (D : ℕ) :=
  univ.filter fun x => ∃ z ∈ A, 4*sep z x < D

omit [NeZero L] in
theorem dist_le (a : x ∈ A) (b : y ∈ A) : sep x y ≤ diam A :=
  (le_sup (f:=fun z => sep x z) b).trans (le_sup (f:=fun v => A.sup fun z => sep v z) a)

omit [NeZero L] in
theorem diam_rank (b : ℕ) (μ : Sites d L → ℕ) (A : Finset (Sites d L)) :
    diam A ≤ dimBox (rank b μ A) :=
  Finset.sup_le fun _ i => Finset.sup_le fun _ j => (rank_ok b μ A).1 _ i _ j

omit [NeZero L] in
theorem halo_iff : x ∈ halo A D ↔ ∃ z ∈ A, 4*sep z x < D := by simp [halo]

omit [NeZero L] in
theorem halo_in (c : A ⊆ B) (d : D ≤ n) : halo A D ⊆ halo B n := by
  intro x e
  obtain ⟨z,a,v⟩ := halo_iff.mp e
  exact halo_iff.mpr ⟨z,c a,v.trans_le d⟩

theorem siblings (u : isolated X A D) (b : B ⊆ X) (t : Disjoint A B) :
    Disjoint (halo A D) (halo B D) := by
  rw [disjoint_left]
  intro w i j
  obtain ⟨x,a,p⟩ := halo_iff.mp i
  obtain ⟨y,c,q⟩ := halo_iff.mp j
  have h := u _ a _ (b c) (disjoint_right.mp t c)
  have e := Loop.triangle x w y
  rw [Loop.reverse w y] at e
  omega

end Trunk
end HH
