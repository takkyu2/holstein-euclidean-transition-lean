module

public import Holstein.TwoSlots

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
    {E : I → ℝ} {A B P Q : COp I} {z : ℂ} {u t : ℝ}

theorem transfer (E : I → ℝ) (p : UnitBound P) (a : UnitBound A) (b : UnitBound B)
    {C s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ih : ∀ U V : COp I, UnitBound U → UnitBound V →
      ‖trace (U * ray E (s+t:ℝ) * V * Q)‖ ≤ C) :
    ‖trace (P * ray E s * A * ray E t * B * Q)‖ ≤ C := by
  refine compare_slots E P A B Q hs ht ?_ ?_
  · intro w hw
    have m := ((p.mul (unitary E hw)).mul a).mul (unitary E (z:=-w) (by simp [hw]))
    have v := ih _ _ m b
    have j : ray E ((s+t:ℝ)-w) = ray E (-w)*ray E (s+t:ℝ) := by
      rw [← ray_add]; congr 1;ring
    rw [j]
    simpa only [Matrix.mul_assoc] using v
  · intro w hw
    have h := unitary E (z:= w-(s+t:ℝ)) (by simp [hw])
    have h' := unitary E (z:= (s+t:ℝ)-w) (by simp [hw])
    have v := ih _ _ p (((h.mul a).mul h').mul b)
    have j : ray E w = ray E (s+t:ℝ)*ray E (w-(s+t:ℝ)) := by
      rw [← ray_add]; congr 1;ring
    conv_lhs => arg 1; arg 1; lhs; lhs; lhs; lhs; rhs; rw [j]
    simpa only [Matrix.mul_assoc] using v

abbrev Slots (I : Type) := List (ℝ × COp I)

def product (E : I → ℝ) (q : Slots I) : COp I := (q.map fun x => ray E x.1 * x.2).prod

def duration (q : Slots I) : ℝ := (q.map Prod.fst).sum

def Bounded (q : Slots I) := ∀ x ∈ q, 0 ≤ x.1 ∧ UnitBound x.2

theorem trace_word (E : I → ℝ) (q : Slots I) (d : Bounded q) (p : UnitBound P)
    (a : UnitBound A) (ht : 0 ≤ t) :
    ‖trace (P * ray E t * A * product E q)‖ ≤ traceZ E (t + duration q) := by
  induction q generalizing P A t with
  | nil => simpa [product,duration] using one_slot E p a t
  | cons z q ih =>
    rcases z with ⟨u,B⟩
    obtain ⟨hu,b⟩ := d (u,B) (by simp)
    have hd : Bounded q := fun x hx => d x (List.mem_cons_of_mem _ hx)
    rw [show product E ((u,B)::q) = ray E u * B * product E q from by
      simp only [product,List.map_cons,List.prod_cons],
      ← Matrix.mul_assoc,← Matrix.mul_assoc]
    refine transfer E p a b ht hu ?_
    intro U V hU hV
    simpa only [duration,List.map_cons,List.sum_cons,add_assoc] using
      ih hd hU hV (add_nonneg ht hu)

theorem holder (E : I → ℝ) (t : ℝ) (ht : 0 ≤ t) (a : UnitBound A)
    (q : Slots I) (d : Bounded q) :
    ‖trace (ray E t * A * product E q)‖ ≤ traceZ E (t + duration q) := by
  simpa only [Matrix.one_mul] using trace_word E q d unit_id a ht

end Word
end HH
