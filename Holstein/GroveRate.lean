module

public import Holstein.GroveTop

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
variable {u v w : ℝ}

def rate (u v : ℝ) (B C : Finset (Roads d L)) : ℝ :=
  u*C.card+v*(B ∩ C).card

theorem rate_nn (a : 0 ≤ u) (b : 0 ≤ v) (B C : Finset (Roads d L)) :
    0 ≤ rate u v B C := by unfold rate;positivity

theorem rate_finish (a : 0 ≤ v) (h : u+v ≤ w) (B C : Finset (Roads d L)) :
    rate u v B C ≤ rate w t ∅ C := by
  have p := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card (show B ∩ C ⊆ C from inter_subset_right))) a
  simp only [rate,empty_inter,card_empty,Nat.cast_zero,mul_zero,add_zero]
  linarith only [p,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) C.card)]

theorem rate_next (b : Disjoint B A) (v u : ℝ) (C : Finset (Roads d L)) :
    rate u v (B ∪ A) C = rate u v B C + v*(A ∩ C).card := by
  have a : Disjoint (B ∩ C) (A ∩ C) :=
    b.mono inter_subset_left inter_subset_left
  simp only [rate,union_inter_distrib_right,card_union_of_disjoint a,Nat.cast_add]
  ring

theorem rate_pay (a : 0 ≤ v) (b : Disjoint B A) (n : A.Nonempty) (h : A ⊆ C) :
    rate u v B C + v ≤ rate u v (B ∪ A) C := by
  rw [rate_next b,inter_eq_left.mpr h]
  have t : (1:ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr n
  exact add_le_add_right (le_mul_of_one_le_right a t) _

theorem clean_univ (S : Finset (Finset (Roads d L))) : Clean S univ :=
  fun _ _ => Or.inl (subset_univ _)

theorem clean_ins :
    Clean (insert A S) B ↔ respects A B ∧ Clean S B := by simp [Clean]

theorem respects.of_sub (p : respects A B) (h : D ⊆ A) : respects D B :=
  p.imp (fun q => h.trans q) (fun q => q.mono_left h)

end Grove
end HH
