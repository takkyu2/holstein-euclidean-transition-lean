module

public import Holstein.CycleTime

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Transport

open Matrix Heat Flow Word Macro

variable {I : Type} [Fintype I] [DecidableEq I]
    {E : I → ℝ} {A B M P Q : COp I} {z : ℂ} {u v : ℝ}

variable {m ρ : ℝ} {q : Slots I}

omit [Fintype I] [DecidableEq I] in
theorem duration_le (v : ∀ x ∈ q, x.1 ≤ ρ) : duration q ≤ q.length * ρ := by
  induction q with
  | nil => simp [duration]
  | cons x q ih =>
    rw [duration_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ ρ]
    exact add_le_add (v _ (List.mem_cons_self ..))
      (ih fun _ h => v _ (List.mem_cons_of_mem _ h))

def least (n : ℕ) := 1 / (n + (1:ℝ))

omit [Fintype I] [DecidableEq I] in
theorem long_slot (s : duration q = 1) :
    ∃ l x r, q = l ++ x :: r ∧ least q.length ≤ x.1 := by
  have e : ∃ x ∈ q, least q.length ≤ x.1 := by
    by_contra! h
    have g := duration_le (fun a b => (h a b).le)
    rw [s,least,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at g
    linarith
  obtain ⟨x,h,z⟩ := e
  obtain ⟨l,r,j⟩ := List.mem_iff_append.mp h
  exact ⟨l,x,r,j,z⟩

def shiftError (m : ℝ) (n : ℕ) := 2*n*error m (least n)

theorem shift_word (hm : 0 ≤ m) (d : Clean E m q) (s : duration q = 1) :
    ‖trace (product E q) - trace (ray E 1 * pieces q)‖ ≤ shiftError m q.length * traceZ E 1 := by
  obtain ⟨l,x,r,h,u⟩ := long_slot s
  subst q
  have j := start_any (l:=l) (r:=x::r) hm
    (show least (l++x::r).length ≤ 1 by
      unfold least
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (by positivity)) d s (fun y t g => by
       rw [List.cons_append,List.cons.injEq] at g
       rw [← g.1];exact u)
  exact j.trans_eq (by unfold shiftError charge;ring)

theorem error_zero (n : ℕ) : Tendsto (fun m => shiftError m n) atTop (𝓝 0) := by
  have h : 0 < least n / 2 := by unfold least;positivity
  have k := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).atTop_mul_const h))
  simpa only [Function.comp_apply,shiftError,error,id_eq,mul_zero] using
    (k.const_mul 4).const_mul (2*(n:ℝ))

end Transport
end HH
