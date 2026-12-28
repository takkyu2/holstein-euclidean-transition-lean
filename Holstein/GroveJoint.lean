module

public import Holstein.GroveClose

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Grove

open scoped ENNReal
open Period Z8 Wave Glow Globe
variable {d L r R N : ℕ} {x y z : Sites d L} {i j : Fin d}
    {A B C D : Finset (Roads d L)} {S T : Finset (Finset (Roads d L))}
    {U V : Glow.Field d L → ℝ} {F G H : Glow.Field d L}
    {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}
    {l o : List (Sites d L)} {k m δ s t : ℝ}
variable [NeZero L] {M M' : Finset (Sites d L)}

def joint (S : Finset (Finset (Roads d L))) : Submodule ℝ (Glow.Field d L) where
  carrier := {F | ∀ A ∈ S, F ∈ flat A}
  zero_mem' _ _ := Submodule.zero_mem _
  add_mem' u v A h := (flat A).add_mem (u A h) (v A h)
  smul_mem' c _ u A h := (flat A).smul_mem c (u A h)

theorem joint_iff : F ∈ joint S ↔ ∀ A ∈ S, F ∈ flat A := Iff.rfl

theorem joint_unit : joint (∅ : Finset (Finset (Roads d L))) = ⊤ := by
  ext v;simp [joint_iff]

theorem joint_insert : joint (insert A S) = joint S ⊓ flat A := by
  ext v;simp [joint_iff,and_comm]

theorem joint_le (S : Finset (Finset (Roads d L))) : flat univ ≤ joint S :=
  fun _ h A _ => flat_le (subset_univ A) h

theorem Clean.guard (p : Clean S A) : preserves (joint S) A := by
  intro F h B b
  rcases p _ b with q|q
  · exact preserves_inside q F (h B b)
  exact preserves_outside q F (h B b)

theorem Clean.permits (p : Clean S A) : Admits (joint S) A := by
  intro F h B b
  rcases p _ b with q|q
  · exact crop q q h
  exact ⟨fun _ => 0,fun i e => by rw [val_off (disjoint_left.mp q e),grad_eval,sub_zero]⟩

end Grove
end HH
