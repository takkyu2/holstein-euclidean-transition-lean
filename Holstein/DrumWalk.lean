module

public import Holstein.DrumTravel

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Period Z8 Glow Globe
variable {L r R n m : ℕ} [NeZero L] {a x y z v w : Sites 2 L} {i : Fin 2}
    {A B : Finset (Roads 2 L)} {F G D : Glow.Field 2 L} {f g : Sites 2 L → ℝ}
    {l j o : List (Sites 2 L)} {X Y : Finset (Sites 2 L)}
    {U V : Glow.Field 2 L → ℝ} {h : Glow.Field 2 L → ℂ} {k t s : ℝ}

open Loop

theorem walk_bound {E : Type} [MetricSpace E] (F : Sites 2 L → E) (u : 0 ≤ t)
    (p : ∀ y, front z n y → ∀ i, dist (F y) (F (y+Period.shift i)) ≤ t)
    (w : front z n x) : dist (F z) (F x) ≤ 2*(n*t) := by
  have single (y : Sites 2 L) (q : front z n y) (i : Fin 2) :
      dist (F (atLine z i y 0)) (F y) ≤ n*t := by
    have j (k : ℕ) (h : k ≤ Loop.pos z i y) :
        dist (F (atLine z i y 0)) (F (atLine z i y k)) ≤ k*t := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [atLine_next,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        exact (dist_triangle _ _ _).trans (add_le_add (ih (by omega))
          (p _ (front_line q i (by omega)) i))
    have e := j _ le_rfl
    rw [atLine_at] at e
    exact e.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (q i)) u)
  have gen (I : Finset (Fin 2)) (y : Sites 2 L) (q : front z n y)
      (b : ∀ i ∉ I, y i = z i) : dist (F z) (F y) ≤ I.card*(n*t) := by
    induction I using Finset.induction_on generalizing y with
    | empty => rw [show y=z from funext fun i => b _ (by simp)];simp
    | @insert i I e ih =>
      have j := ih (atLine z i y 0) (front_line q i (Nat.zero_le _)) (by
        intro j a
        by_cases h : j=i
        · subst j;simp [atLine]
        simp [atLine,h,b j (by simp [h,a])])
      rw [card_insert_of_notMem e,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add j (single _ q i))
  simpa using gen univ x w (by simp)

theorem oscillate {E : Type} [MetricSpace E] (F : Sites 2 L → E) (u : 0 ≤ t)
    (p : ∀ y, sep y z ≤ n → ∀ i, dist (F y) (F (y+Period.shift i)) ≤ t)
    (b : 2*n < L) (a : sep x z ≤ n) (d : sep y z ≤ n) :
    dist (F x) (F y) ≤ 8*n*t := by
  have e (w) (h : sep w z ≤ n) := walk_bound F u
    (fun y c => p _ ((start_ball b).mp c)) ((start_ball b).mpr h)
  have i := e x a
  have j := e y d
  refine (dist_triangle _ _ _).trans ((add_le_add ((dist_comm ..).trans_le i) j).trans ?_)
  push_cast
  exact le_of_eq (by ring)

theorem travel_bound (f : Sites 2 L → ℝ) (z : Sites 2 L) (b : 4*r < L)
    (g : sep v 0 ≤ 2*r) :
    ∑ x ∈ cube z r, (f x - f (x+v))^2 ≤
      (16*r*‖limitTo (box z (3*r)) (grad f)‖)^2 := by
  have p := oscillate (travel f z r) (norm_nonneg (limitTo (box z (3*r)) (grad f)))
    (fun y t i => by rw [dist_eq_norm];exact travel_step _ _ (by omega))
    (n:=2*r) (by omega) (x:=0) (by rw [sep_self];omega) g
  rw [dist_eq_norm,Nat.cast_mul,Nat.cast_ofNat,show (8:ℝ)*(2*r) = 16*r by ring] at p
  have w := pow_le_pow_left₀ (norm_nonneg _) p 2
  rw [travel_sq] at w
  simpa only [add_zero] using w

end Drum
end HH
