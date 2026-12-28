module

public import Holstein.EdgePenalty

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

/-- A probability on a finite set. -/
structure Dist (X : Type) [Fintype X] where
  w : X → ℝ
  nn : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

namespace Dist

variable {X Y : Type} [Fintype X] [Fintype Y]

def avg (p : Dist X) (f : X → ℝ) := ∑ x, p.w x * f x

variable (p : Dist X)

theorem add (f g : X → ℝ) : p.avg (fun x => f x + g x) = p.avg f + p.avg g := by
  simp only [avg,mul_add,sum_add_distrib]
theorem sub (f g : X → ℝ) : p.avg (fun x => f x - g x) = p.avg f - p.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]
theorem const (a : ℝ) : p.avg (fun _ => a) = a := by rw [avg,← sum_mul,p.total,one_mul]
theorem scale (a : ℝ) (f : X → ℝ) : p.avg (fun x => a*f x) = a*p.avg f := by
  simp only [avg,mul_sum,mul_left_comm a]
theorem sum {I : Type} (D : Finset I) (f : X → I → ℝ) :
    p.avg (fun x => ∑ i ∈ D, f x i) = ∑ i ∈ D, p.avg (fun x => f x i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem le {f g : X → ℝ} (h : ∀ x, 0 < p.w x → f x ≤ g x) : p.avg f ≤ p.avg g := by
  refine sum_le_sum fun x _ => ?_
  rcases (p.nn x).eq_or_lt with u|u
  · rw [← u,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x u) u.le

theorem eq {f g : X → ℝ} (h : ∀ x, 0 < p.w x → f x = g x) : p.avg f = p.avg g :=
  le_antisymm (p.le (fun x u => (h x u).le)) (p.le fun x u => (h x u).ge)

theorem bound {f : X → ℝ} {b : ℝ} (h : ∀ x, 0 < p.w x → f x ≤ b) :
    p.avg f ≤ b := (p.le (g:=fun _ => b) h).trans_eq (p.const b)
theorem below {f : X → ℝ} {b : ℝ} (h : ∀ x, 0 < p.w x → b ≤ f x) :
    b ≤ p.avg f := (p.const b).symm.trans_le (p.le h)

theorem move (q : Dist Y) (f : X → Y → ℝ) :
    p.avg (fun x => q.avg (f x)) = q.avg (fun y => p.avg (fun x => f x y)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

open scoped Classical

def prob (P : X → Prop) := p.avg fun x => if P x then 1 else 0

theorem prob_formula (P : X → Prop) : p.prob P = ∑ x, if P x then p.w x else 0 := by
  simp [prob,avg]
theorem prob_nn (P : X → Prop) : 0 ≤ p.prob P :=
  p.below fun _ _ => by split <;> simp
theorem prob_le_one (P : X → Prop) : p.prob P ≤ 1 :=
  p.bound fun _ _ => by split <;> simp
theorem prob_mono {P Q : X → Prop} (h : ∀ x, 0 < p.w x → P x → Q x) :
    p.prob P ≤ p.prob Q := by
  apply p.le
  intro x hx
  specialize h x hx
  split_ifs <;> grind

theorem atom_le {x : X} (P : X → Prop) (u : P x) : p.w x ≤ p.prob P := by
  rw [prob_formula]
  exact le_trans (by rw [ite_eq_left u])
    (single_le_sum (f:=fun y => if P y then p.w y else 0)
      (fun y _ => by split; exact p.nn _; exact le_rfl) (mem_univ x))

end Dist

end Wall
end HH
