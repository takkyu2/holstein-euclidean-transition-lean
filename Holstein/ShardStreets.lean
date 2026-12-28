module

public import Holstein.ShardValid
public import Holstein.StarChoice

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

variable {d L N : ℕ} [NeZero L] (v : d ≤ 3) (h : 3 ≤ L)
    (S : Trial ρ₀) (x : Tri.Config d N L)
open Period


theorem cover (L : ℕ) [NeZero L] (a : 2 ≤ d) : Covers (streets d L) :=
  fun x => ⟨(x,⟨0,by omega⟩),rfl⟩

theorem street_neat (d : ℕ) (h : 3 ≤ L) : Neat (streets d L) := by
  have ne (x : Sites d L) (i : Fin d) : x ≠ x+Period.shift i := by
    simpa [Period.shift,eq_comm] using Z8.delta_ne (L:=L) h i true
  refine ⟨fun i => ne _ _,?_⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ u r
  simp only [streets] at u r
  rcases u with t|t <;> rcases r with w|w
  · exact (ne x i (t.trans w.symm)).elim
  · subst y;rw [(Z8.delta_inj h (add_left_cancel w)).1]
  · have m : (Period.shift i : Sites d L) = -Period.shift j := by
      apply add_left_cancel (a:=x)
      rw [w,t,add_neg_cancel_right]
    rw [Period.shift,Period.shift,show -(Z8.delta j true : Sites d L) = Z8.delta j false by
      simp [Z8.delta,Pi.single_neg]] at m
    cases (Z8.delta_inj h m).2
  exact (ne x i (t.trans w.symm)).elim

theorem adjacent (v : d ≤ 3) (i : Roads d L) :
    (streets d L i).2 ∈ (grid v L).stars (streets d L i).1 :=
  mem_insert_of_mem (mem_union_left _ (mem_image.mpr
    ⟨Period.shift i.2,mem_image.mpr ⟨i.2,mem_univ _,rfl⟩,rfl⟩))

theorem touch_size (v : d ≤ 3) (A : Finset (Sites d L)) :
    (touch (streets d L) A).card ≤ 6*A.card := by
  let Y := A ×ˢ (univ : Finset (Fin d))
  let f : Roads d L → Roads d L := fun i => (i.1-Period.shift i.2,i.2)
  have b : touch (streets d L) A ⊆ Y ∪ Y.image f := by
    intro i t
    rcases (mem_touch ..).mp t with w|w
    · exact mem_union_left _ (mem_product.mpr ⟨w,mem_univ _⟩)
    exact mem_union_right _ (mem_image.mpr
      ⟨((streets d L i).2,i.2),mem_product.mpr ⟨w,mem_univ _⟩,by simp [f,streets]⟩)
  have a : Y.card ≤ A.card * 3 := by
    simp only [Y,card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ v
  exact (card_le_card b).trans ((card_union_le ..).trans
    ((Nat.add_le_add a (card_image_le.trans a)).trans (by omega)))

end Shard
end HH
