module

public import Holstein.DrumNearby
public import Holstein.SpreadDual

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
open Grove
variable {p : List (Token 2 L)} {b : ℕ} {α γ : Token 2 L} {S : Finset (Finset (Roads 2 L))}

open Spread

def weigh (f g : Sites 2 L → ℝ) := ∑ y, f y*g y

theorem route_pay (q : Move x r f g t) (u : Sites 2 L → ℝ) :
    |weigh f u - weigh g u| ≤ t*‖grad u‖ := by
  obtain ⟨G,a⟩ := q
  have j : inner ℝ G (grad u) = weigh f u-weigh g u := by
    rw [Spread.parts];simp only [weigh,a.law,sub_mul,sum_sub_distrib]
  rw [← j]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right a.bound (norm_nonneg _))

theorem whole_move (h : 0 < m) (p : sep x y ≤ r*m) (z : Sites 2 L) :
    Move z L (pool m x) (pool m y) (8*r) := by
  by_cases b : 2*(r*m) < L
  · have q (v : Sites 2 L) (a : sep v y ≤ r*m) :
        Move z L (pool m (Loop.lower y (r*m))) (pool m v) (4*r) := by
      refine (walk h ((Loop.start_ball b).mpr a)).expand (fun w _ => sep_bound w z) ?_
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc _ _ (toll ..),mul_assoc _ (m:ℝ),toll_two h];exact le_of_eq (by ring)
    have u := (q x p).back.trans (q y (by rw [sep_self];omega))
    exact u.pad le_rfl (by linarith)
  have w : Loop.front x (2*(r*m)) y := fun i => (Loop.pos_small ..).le.trans (by omega)
  refine (walk h w).expand (fun a _ => sep_bound a z) ?_
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc _ _ (toll ..),mul_assoc _ (m:ℝ),toll_two h]
  linarith only [Nat.cast_nonneg (α:=ℝ) r]

theorem inflate (h : 0 < m) (q : 2^n * m ≤ L) (z : Sites 2 L) :
    Move z L (pool m z) (pool (2^n*m) z) (2*n) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul,Nat.cast_zero,mul_zero];exact stationary ..
  | succ n ih =>
    rw [pow_succ',mul_assoc] at q ⊢
    have t : 0 < 2^n*m := by positivity
    have u := (ih (by omega)).trans ((Spread.grow t q z).pad q le_rfl)
    rw [toll_two t] at u
    exact u.pad le_rfl (by push_cast;linarith)

theorem pool_flow (x y : Sites 2 L) (h : 0 < m) :
    ∃ F : Glow.Field 2 L, ∀ u, inner ℝ F (grad u) = weigh (pool m x) u-weigh (pool m y) u := by
  obtain ⟨F,a⟩ := whole_move h (r:=L) ((sep_bound x y).trans (Nat.le_mul_of_pos_right L h)) x
  refine ⟨F,fun u => ?_⟩
  rw [Spread.parts];simp only [a.law,weigh,sub_mul,sum_sub_distrib]

end Drum
end HH
