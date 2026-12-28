module

public import Holstein.DrumBlend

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

def allowance (n : ℕ) : ℝ := (1/4)^n / 4096

theorem allowance_nn (n : ℕ) : 0 ≤ allowance n := by unfold allowance;positivity

theorem allowance_step (n : ℕ) : allowance (n+1) = allowance n /4 := by
  rw [allowance,allowance,pow_succ];ring

theorem allowance_cost (n : ℕ) : (2:ℝ)^(n+1)*allowance n = slack n/2048 := by
  rw [allowance,pow_succ,slack,unit,one_div,one_div,inv_pow,
    show (4:ℝ)=2^2 by norm_num,← pow_mul,mul_comm 2 n,pow_mul]
  field_simp
  ring

open scoped Classical in
def alert (p : List (Token 2 L)) (n : ℕ) (x : Sites 2 L) : ℝ :=
  if Hit p n x then 1 else 0

open scoped Classical in
def alarm (p : List (Token 2 L)) (n : ℕ) (x : Sites 2 L) : ℝ :=
  if ∃ m, n < m ∧ Hit p m x then 1 else 0

omit [NeZero L] in
theorem alarm_nn (p : List (Token 2 L)) (n : ℕ) (x : Sites 2 L) :
    0 ≤ alarm p n x := by unfold alarm;split <;> norm_num

omit [NeZero L] in
theorem alarm_step (p : List (Token 2 L)) (n : ℕ) (x : Sites 2 L) :
    alarm p n x ≤ alarm p (n+1) x + alert p (n+1) x := by
  classical
  unfold alarm alert
  split
  next h =>
    obtain ⟨m,u,i⟩ := h
    by_cases a : n+1 = m
    · subst m;rw [ite_eq_left i];split <;> norm_num
    rw [ite_eq_left (show ∃ m, n+1 < m ∧ Hit p m x from ⟨m,by omega,i⟩)]
    split <;> norm_num
  split <;> split <;> norm_num

theorem Layout.alert_le (q : Layout p) (n : ℕ) (x : Sites 2 L) :
    window n (alert p n) x ≤ allowance n := by
  classical
  have e : (∑ v : Shifts L n, alert p n (x+v.val)) = ((Drum.spots p n x).card:ℝ) := by
    simp [alert,Drum.spots]
  rw [window,mix,e,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  have t : ((Drum.spots p n x).card:ℝ) * ((2:ℝ)^(2*n+10))^2 ≤ Fintype.card (Shifts L n) :=
    by exact_mod_cast q.spots n x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t (allowance_nn n))
  rw [mul_left_comm]
  refine le_mul_of_one_le_right (by positivity) ?_
  rw [allowance,one_div,inv_pow,show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_mul,
    inv_eq_one_div,div_div,div_mul_eq_mul_div,one_mul,
    one_le_div (by positivity),show (4096:ℝ) = 2^12 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem Layout.alarm_le (q : Layout p) (n : ℕ) :
    mix (alarm p n) ≤ allowance n := by
  have g (j n : ℕ) (b : ∀ a ∈ p, a.n ≤ n+j) :
      mix (alarm p n) ≤ allowance n := by
    induction j generalizing n with
    | zero =>
      refine mix_le fun x => ?_
      have i : ¬∃ m, n < m ∧ Hit p m x := by
        rintro ⟨_,h,a,t,rfl,_⟩
        have := b a t;omega
      rw [alarm,ite_eq_right i]
      exact allowance_nn _
    | succ j ih =>
      have d := ih (n+1) (by intro a t;have := b a t;omega)
      have i := mix_le (q.alert_le (n+1))
      rw [window_total] at i
      refine (mix_mono (alarm_step p n)).trans ?_
      rw [mix_add]
      rw [allowance_step] at d i
      linarith only [d,i,allowance_nn n]
  apply g L
  intro a t
  have i : a.n ≤ outer a.n := (Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have := q.size _ t;omega

end Drum
end HH
