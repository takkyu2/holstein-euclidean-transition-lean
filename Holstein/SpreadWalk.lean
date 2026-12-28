module

public import Holstein.SpreadStep

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Spread

open Period Z8 Loop
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {n m s : ℕ} {A B : ℝ} {f g h : Sites d L → ℝ} {F G : Glow.Field d L}

omit [NeZero L] in
theorem front_near (w : front z n x) : sep x z ≤ n :=
  Finset.sup_le fun i _ => (min_le_left ..).trans (w i)

theorem along (p : 0 < m) (w : front z n x) (i : Fin d) :
    Move z (n+m) (pool m (atLine z i x 0)) (pool m x) (n*toll d m) := by
  have t (k : ℕ) (h : k ≤ Loop.pos z i x) :
      Move z (n+m) (pool m (atLine z i x 0)) (pool m (atLine z i x k)) (k*toll d m) := by
    induction k with
    | zero => rw [Nat.cast_zero,zero_mul];exact stationary ..
    | succ k ih =>
      have u := ih (by omega)
      have e := front_near (front_line w i (show k ≤ Loop.pos z i x by omega))
      rw [atLine_next,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact u.trans (advance p i (Nat.add_le_add_right e _))
  have j := t _ le_rfl
  rw [atLine_at] at j
  exact j.pad le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (w i)) (Real.sqrt_nonneg _))

theorem walk (p : 0 < m) (w : front z n x) :
    Move z (n+m) (pool m z) (pool m x) (d*(n*toll d m)) := by
  have gen (s : Finset (Fin d)) (y : Sites d L) (t : front z n y)
      (f : ∀ i ∉ s, y i = z i) :
      Move z (n+m) (pool m z) (pool m y) (s.card*(n*toll d m)) := by
    induction s using Finset.induction_on generalizing y with
    | empty =>
      rw [show y=z from funext fun i => f _ (by simp),card_empty,Nat.cast_zero,zero_mul]
      exact stationary ..
    | @insert i s e ih =>
      have u := ih (atLine z i y 0) (front_line t i (Nat.zero_le _)) (by
        intro j a
        by_cases h : j=i
        · subst j;simp [atLine]
        simp [atLine,h,f j (by simp [h,a])])
      rw [card_insert_of_notMem e,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact u.trans (along p t i)
  simpa using gen univ x w (by simp)

end Spread
end HH
