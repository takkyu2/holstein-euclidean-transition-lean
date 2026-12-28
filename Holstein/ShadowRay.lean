module

public import Holstein.Shadow
public import Holstein.WebUnion

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {d L : ℕ} [NeZero L] {S : Type}
variable (M : Model (Z8.Box d L) S) {i j : Z8.Box d L} {B E : Finset (Z8.Box d L × Z8.Box d L)}
open Web
variable {t r : Z8.Box d L} {z : Z8.Box d L → ℝ}

def rearRay (t : Z8.Box d L) (E : Finset (Z8.Box d L × Z8.Box d L)) :=
  univ.filter fun i => ∃ n < E.card, (i+n • t,t) ∈ E

def footprint (t : Z8.Box d L) (E : Finset (Z8.Box d L × Z8.Box d L)) :=
  if M.Proper E then (if 2*E.card < L then rearRay t E else univ) else ∅

theorem rearRay_size (t : Z8.Box d L) (E : Finset (Z8.Box d L × Z8.Box d L)) :
    (rearRay t E).card ≤ E.card * E.card := by
  have h : rearRay t E ⊆ (E ×ˢ range E.card).image (fun e => e.1.1-e.2 • t) := by
    intro i v
    obtain ⟨n,r,y⟩ := (mem_filter.mp v).2
    exact mem_image.mpr ⟨((i+n • t,t),n),mem_product.mpr ⟨y,mem_range.mpr r⟩,
      add_sub_cancel_right ..⟩
  exact (card_le_card h).trans (card_image_le.trans_eq (by rw [card_product,card_range]))

theorem in_shade (u : i ∈ M.footprint t E) : M.Proper E ∧
    (2*E.card < L → ∃ n < E.card, (i+n • t,t) ∈ E) := by
  unfold footprint at u
  split at u
  · next h =>
      refine ⟨h,fun r => ?_⟩
      rw [ite_eq_left r] at u
      exact (mem_filter.mp u).2
  simp at u

theorem traced (u : i ∈ M.footprint t E) (n : 2*E.card < L) :
    ∃ e ∈ M.origins i i t E.card, e ∈ E := by
  obtain ⟨k,y,p⟩ := (M.in_shade u).2 n
  rw [origins,ite_eq_left n]
  exact ⟨_,mem_union_left _ (mem_image.mpr ⟨k,mem_range.mpr y,rfl⟩),p⟩

end Wall.Model
end HH
