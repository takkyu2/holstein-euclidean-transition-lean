module

public import Holstein.MobiusSet

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas

open Wall

variable {V K : Type} [DecidableEq V] [CommRing K]
variable {A B : Finset V} {i : V}

omit [DecidableEq V] in
theorem mob_eq {f g : Finset V → K} (a : ∀ B ⊆ A, f B = g B) : mob f A = mob g A :=
  sum_congr rfl fun B h => congrArg (_ * ·) (a B (mem_powerset.mp h))

theorem mob_factor (f : Finset V → K) (h : Disjoint A B)
    (e : ∀ a ⊆ A, ∀ b ⊆ B, f (a ∪ b) = f a*f b) : mob f (A ∪ B) = mob f A * mob f B := by
  rw [mob_union f h,mob,mob,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [mob,mob,mul_sum,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [e a (mem_powerset.mp ha) b (mem_powerset.mp hb)]
  ring

omit [DecidableEq V] in
theorem mob_sum {J : Type} (s : Finset J) (f : J → Finset V → K) (A : Finset V) :
    mob (fun B => ∑ j ∈ s, f j B) A = ∑ j ∈ s, mob (f j) A := by
  unfold mob
  simp only [mul_sum]
  rw [sum_comm]

theorem mob_missing (f : Finset V → K) (h : i ∈ A)
    (g : ∀ b ⊆ A.erase i, f (insert i b) = f b) : mob f A = 0 := by
  conv_lhs => arg 2;rw [← insert_erase h]
  rw [mob_insert _ (notMem_erase _ _),mob_eq g,sub_self]

omit [DecidableEq V] in
theorem mob_scale (f : Finset V → K) (q : K) (A : Finset V) :
    mob (fun B => q * f B) A = q * mob f A := by
  unfold mob
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

end Gas
end HH
