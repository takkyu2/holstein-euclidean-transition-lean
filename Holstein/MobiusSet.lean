module

public import Holstein.Diagram

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas

open Wall

variable {V K : Type} [DecidableEq V] [CommRing K]
variable {A B : Finset V} {i : V}

def mob (f : Finset V → K) (A : Finset V) :=
  ∑ B ∈ A.powerset, (-1 : K)^(A.card-B.card) * f B

omit [DecidableEq V] in
theorem mob_empty (f : Finset V → K) : mob f ∅ = f ∅ := by simp [mob]

omit [DecidableEq V] in
theorem mob_sub (f g : Finset V → K) (A : Finset V) :
    mob (fun B => f B - g B) A = mob f A - mob g A := by
  simp only [mob,mul_sub,sum_sub_distrib]

theorem mob_insert (f : Finset V → K) (h : i ∉ A) :
    mob f (insert i A) = mob (fun B => f (insert i B)) A - mob f A := by
  rw [mob,sum_powerset_insert h,add_comm,sub_eq_add_neg,mob,mob,← sum_neg_distrib]
  rw [card_insert_of_notMem h]
  apply congrArg₂ (·+·) <;> refine sum_congr rfl fun B l => ?_
  · rw [card_insert_of_notMem (fun e => h (mem_powerset.mp l e)),Nat.add_sub_add_right]
  · have n := card_le_card (mem_powerset.mp l)
    rw [show A.card+1-B.card = A.card-B.card+1 by omega,pow_succ]
    ring

theorem recover (f : Finset V → K) (A : Finset V) :
    ∑ B ∈ A.powerset, mob f B = f A := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [mob_empty]
  | @insert i A h ih =>
    rw [sum_powerset_insert h]
    have e (B : Finset V) (l : B ∈ A.powerset) := mob_insert f
      (i:=i) (A:=B) (fun t => h (mem_powerset.mp l t))
    rw [sum_congr rfl e,sum_sub_distrib,ih,ih]
    ring

theorem mob_union (f : Finset V → K) (h : Disjoint A B) :
    mob f (A ∪ B) = mob (fun a => mob (fun b => f (a ∪ b)) B) A := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [mob_empty]
  | @insert i A g ih =>
    have e := disjoint_insert_left.mp h
    rw [insert_union,mob_insert _ (show i ∉ A ∪ B by simp [g,e.1]),mob_insert _ g,ih _ e.2,
      ih _ e.2]
    simp only [insert_union]

end Gas
end HH
