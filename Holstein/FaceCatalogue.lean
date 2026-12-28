module

public import Holstein.FaceShape

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {d L : ℕ} [NeZero L] {S : Type}
variable (M : Model (Z8.Box d L) S) {i j : Z8.Box d L} {B E : Finset (Z8.Box d L × Z8.Box d L)}

def origins (i j t : Z8.Box d L) (k : ℕ) :=
  if 2*k < L then rays i j t k else M.links

def closeSets (i j t : Z8.Box d L) (k : ℕ) :=
  rooted M.along (M.origins i j t k) k

theorem origin_bound (u : M.dirs = axes d L) (b : d ≤ 3) (i j t : Z8.Box d L)
    (k : ℕ) : (M.origins i j t k).card ≤ 2*k+3*(2*k)^3 := by
  rw [origins]
  split
  · refine (card_union_le ..).trans ?_
    refine (Nat.add_le_add (card_image_le.trans_eq (card_range _))
      (card_image_le.trans_eq (card_range _))).trans ?_
    omega
  · next h =>
      rw [links,card_product,card_univ]
      have e : Fintype.card (Z8.Box d L) = L^d := by simp [Z8.Box]
      rw [e,mul_comm]
      have v : L^d ≤ (2*k)^3 :=
        (Nat.pow_le_pow_right (NeZero.pos L) b).trans (Nat.pow_le_pow_left (by omega) _)
      exact (Nat.mul_le_mul ((M.axis_count u).trans b) v).trans (Nat.le_add_left ..)

theorem close_bound (u : M.dirs = axes d L) (b : d ≤ 3) (i j t : Z8.Box d L)
    (k : ℕ) : (M.closeSets i j t k).card ≤ (2*k+3*(2*k)^3)*156^(2*(k-1)) :=
  (rooted_bound M.along (M.along_bound ((M.axis_count u).trans b)) _ k).trans
    (Nat.mul_le_mul_right _ (M.origin_bound u b i j t k))

theorem short_exact {z : Z8.Box d L → ℝ} {k : Z8.Box d L × Z8.Box d L}
    (u : M.dirs = axes d L) (m : 2 ≤ d) (g : 2*(M.partOf z k).card < L) :
    ∃ F, M.Gradient z k F := by
  obtain ⟨a,h⟩ := clear_faces g
  refine M.primitive (M.axis_span u) (M.closed_part z k) (M.shifted_thin a u m) ?_
  intro x t r
  rw [differential,ite_eq_right]
  exact fun l => r (h _ l).1

end Wall.Model
end HH
