module

public import Holstein.DrumAlarm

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

def reserve (p : List (Token 2 L)) (n : ℕ) (x : Sites 2 L) :=
  (2:ℝ)^(n+1) * roll n (alarm p n) x

def Clear (p : List (Token 2 L)) (n : ℕ) (x : Sites 2 L) :=
  ∀ a ∈ p, outer n ≤ patch a.n → 128*patch a.n < sep x a.z

theorem reserve_nn (p : List (Token 2 L)) (n : ℕ) (x : Sites 2 L) :
    0 ≤ reserve p n x := mul_nonneg (by positivity) (roll_nn n (alarm_nn _ _) x)

theorem Layout.clear (q : Layout p) (d : reserve p n x < 2) : Clear p n x := by
  intro a t u
  by_contra! h
  have i : n < a.n := by
    by_contra! j
    have e : patch a.n ≤ 2^(1016*n+1) := by
      rw [patch_eq];exact Nat.pow_le_pow_right (by decide) (by omega)
    have b := q.rank a t
    have y : 2^(1016*n+1) < outer n :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have m : roll n (alarm p n) x = 1 := by
    refine roll_on n fun w g => ?_
    have k : Hit p a.n w := ⟨a,t,rfl,(Loop.triangle w x a.z).trans (by unfold cloud;omega)⟩
    exact ite_eq_left ⟨a.n,i,k⟩
  rw [reserve,m,mul_one] at d
  exact (not_lt.mpr (show (2:ℝ) ≤ 2^(n+1) by
    simpa only [pow_one] using pow_le_pow_right₀ (a:=(2:ℝ)) (by norm_num)
      (show 1 ≤ n+1 by omega))) d

theorem Layout.next (q : Layout p) (n : ℕ) (x : Sites 2 L) :
    window (n+1) (reserve p n) x ≤ reserve p (n+1) x / 2 + slack n/8192 := by
  have i := roll_mono (n+1) (alarm_step p n) x
  rw [roll_add] at i
  have j : roll (n+1) (alert p (n+1)) x ≤ allowance (n+1) := by
    rw [roll,roll_comm]
    exact roll_le _ (q.alert_le _) _
  have e : window (n+1) (reserve p n) x = (2:ℝ)^(n+1) * roll (n+1) (alarm p n) x :=
    mix_mul _ _
  rw [e,reserve,pow_succ (2:ℝ) (n+1)]
  rw [allowance_step] at j
  linarith only [mul_le_mul_of_nonneg_left (i.trans (add_le_add_right j _))
    (show (0:ℝ) ≤ 2^(n+1) by positivity),allowance_cost n]

theorem Layout.total (q : Layout p) (n : ℕ) : mix (reserve p n) ≤ slack n/2048 := by
  unfold reserve
  rw [mix_mul,roll_total,← allowance_cost]
  exact mul_le_mul_of_nonneg_left (q.alarm_le n) (by positivity)

end Drum
end HH
