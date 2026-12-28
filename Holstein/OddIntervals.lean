module

public import Holstein.SinglePropagation

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat

variable {I : Type} [Fintype I] [DecidableEq I]
    {E : I → ℝ} {A B P Q : COp I} {z : ℂ} {u t : ℝ}

def Legal (q : List (Interval I)) := ∀ x ∈ q, 0 ≤ x.1 ∧ UnitBound x.2.2

def lengthSum (q : List (Interval I)) := (q.map Prod.fst).sum

def ordered (E : I → ℝ) (d : I → Bool) (P : COp I) (q : List (Interval I)) :=
  trace (P * product E (q.map (slot d)))

theorem timing (d : I → Bool) (q : List (Interval I)) :
    duration (q.map (slot d)) = lengthSum q := by
  simp [duration,lengthSum,Function.comp_def,slot]

theorem bounded (d : I → Bool) {q : List (Interval I)} (h : Legal q) :
    Bounded (q.map (slot d)) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact ⟨(h y hy).1,accepted d (h y hy).2⟩

theorem average_ordered (E : I → ℝ) (d : I → Bool) (p : UnitBound P)
    {q : List (Interval I)} (h : Legal q) (t : 0 < lengthSum q) :
    ‖ordered E d P q‖ ≤ traceZ E (lengthSum q) := by
  cases q with
  | nil => simp [lengthSum] at t
  | cons x q =>
    have u := h x (by simp)
    have r : Legal q := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have a := trace_word E _ (bounded d r) p (accepted d u.2) u.1
    rw [timing] at a
    simpa only [ordered,Matrix.mul_assoc,product,lengthSum,List.map_cons,List.prod_cons,
      List.sum_cons,slot] using a

theorem word_price (E : I → ℝ) (d : I → Bool) (p : UnitBound P)
    {q : List (Interval I)} (h : Legal q) (t : 0 < lengthSum q) :
    ‖ordered E d P q‖ ≤ exp (-bill q / 8) * traceZ (reduced d E) (lengthSum q) := by
  have g := average_ordered (reduced d E) d p h t
  rw [ordered,shift_list,Matrix.mul_smul,trace_smul,smul_eq_mul,norm_mul,rebate,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left g (exp_pos _).le

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {t μ D β : ℝ} {w : Edge X → ℝ} {U : Op (Basis X K)}

variable [Nonempty X]

theorem T2 (hw : Budget w D) (a : Frame w t U) (small : allowance X D t μ ≤ 1/48)
    (large : 256*vol X + 2 ≤ β) {R : COp (Basis X K)} (p : UnitBound R)
    {q : List (Interval (Basis X K))} (h : Legal q) (hβ : lengthSum q = β) :
    ‖ordered (levels (ham K w t μ) U) oddSector R q‖ / Z (ham K w t μ) U β ≤
      2 * exp (-bill q/8) := by
  have b := vol_pos X
  have r := word_price (levels (ham K w t μ) U) oddSector p h (by linarith)
  rw [hβ] at r
  rw [div_le_iff₀ (Z_pos ..),mul_comm 2,mul_assoc]
  exact r.trans (mul_le_mul_of_nonneg_left (reduced_Z hw a small large) (exp_pos _).le)

end Word
end HH
