module

public import Holstein.ShadowOff
public import Holstein.ShadowMargin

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

def portion (t : Z8.Box d L) (E : Finset (Z8.Box d L × Z8.Box d L)) : ℝ :=
  if 2*E.card < L then (M.footprint t E).card / (L:ℝ) else 0

theorem portion_nn (t : Z8.Box d L) (E : Finset (Z8.Box d L × Z8.Box d L)) :
    0 ≤ M.portion t E := by unfold portion;split <;> positivity

theorem portion_le (t : Z8.Box d L) (E : Finset (Z8.Box d L × Z8.Box d L)) :
    M.portion t E * L ≤ (M.footprint t E).card := by
  have p : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos _)
  unfold portion
  split
  · rw [div_mul_cancel₀ _ p.ne']
  · rw [zero_mul];exact Nat.cast_nonneg _

theorem portion_rate (t : Z8.Box d L) (E : Finset (Z8.Box d L × Z8.Box d L)) :
    M.portion t E ≤ rate E := by
  unfold portion rate
  split
  · next h =>
      unfold footprint
      rw [ite_eq_left h]
      split
      · have g := (rearRay_size t E).trans (Nat.mul_le_mul_left E.card (show E.card ≤ L by omega))
        rw [div_le_iff₀ (show (0:ℝ) < L by exact_mod_cast NeZero.pos L)]
        have y : ((rearRay t E).card:ℝ) ≤ (E.card:ℝ)*L := by exact_mod_cast g
        linarith only [y,Nat.cast_nonneg (α:=ℝ) (rearRay t E).card]
      · simp
  positivity

theorem coverage (t : Z8.Box d L) (z : Z8.Box d L → ℝ) (i : Z8.Box d L)
    (p : i ∉ M.shadowed t z) :
    (M.shadowed t z).card / (L:ℝ) ≤ ∑ E ∈ M.plates z, M.portion t E := by
  have h := (card_biUnion_le (s:=M.plates z) (t:=M.footprint t))
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)) ?_
  rw [Nat.cast_sum,Finset.sum_div]
  refine sum_le_sum fun E g => ?_
  obtain ⟨_,k,rfl⟩ := M.is_plate.mp g
  rw [portion,ite_eq_left (M.off_all p k).1]

end Wall.Model
end HH
