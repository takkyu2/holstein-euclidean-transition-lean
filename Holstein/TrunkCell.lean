module

public import Holstein.TrunkHalo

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

def cell (X A : Finset (Sites d L)) :=
  univ.filter fun x => ∃ y ∈ A, ∀ z ∈ X, z ∉ A → sep y x < sep z x

def area (X A : Finset (Sites d L)) := cell X A ∩ halo A (diam A)

omit [NeZero L] in
theorem member : x ∈ cell X A ↔ ∃ y ∈ A, ∀ z ∈ X, z ∉ A → sep y x < sep z x := by
  simp [cell]

omit [NeZero L] in
theorem cell_in (X : Finset (Sites d L)) (h : A ⊆ B) : cell X A ⊆ cell X B := by
  intro x e
  obtain ⟨y,t,u⟩ := member.mp e
  exact member.mpr ⟨y,h t,fun _ g p => u _ g (mt (@h _) p)⟩

omit [NeZero L] in
theorem areas_in (X : Finset (Sites d L)) (h : A ⊆ B) : area X A ⊆ area X B :=
  inter_subset_inter (cell_in X h)
    (halo_in h (Finset.sup_le fun _ a => Finset.sup_le fun _ b => dist_le (h a) (h b)))

omit [NeZero L] in
theorem cell_disjoint (p : A ⊆ X) (q : B ⊆ X) (t : Disjoint A B) :
    Disjoint (cell X A) (cell X B) := by
  rw [disjoint_left]
  intro u a b
  obtain ⟨x,i,h⟩ := member.mp a
  obtain ⟨y,j,g⟩ := member.mp b
  exact (h y (q j) (disjoint_right.mp t j)).not_ge (g x (p i) (disjoint_left.mp t i)).le

theorem isolated.cell (h : isolated X A D) : halo A D ⊆ Trunk.cell X A := by
  intro x e
  obtain ⟨y,j,t⟩ := halo_iff.mp e
  refine member.mpr ⟨y,j,fun z p q => ?_⟩
  have a := h y j z p q
  have b := Loop.triangle y x z
  rw [Loop.reverse x z] at b
  omega

end Trunk
end HH
