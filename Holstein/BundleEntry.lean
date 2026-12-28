module

public import Holstein.TransferGraph

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bundle

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port

variable {V I R : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [CommSemiring R]


omit [Fintype I] [Fintype V] [DecidableEq I] in
theorem patch (x y : V → I) (v : V) :
    Function.update x v (y v) = y ↔ ∀ i, i ≠ v → x i = y i := by
  constructor
  · intro h i e
    simpa only [Function.update_of_ne e] using congrFun h i
  intro h
  funext i
  by_cases e : i = v
  · subst i;exact Function.update_self ..
  rw [Function.update_of_ne e,h i e]

omit [Fintype I] in
theorem slot_place (v : V) (A : Matrix I I R) (x y : V → I) :
    slot v A x y = if Function.update x v (y v) = y then A (x v) (y v) else 0 := by
  rw [slot_entry]
  simp only [patch]
  split
  · next h =>
    have t : (∏ w ∈ univ.erase v, (1:Matrix I I R) (x w) (y w)) = 1 := by
      refine prod_eq_one fun i hi => ?_
      rw [Matrix.one_apply,ite_eq_left (h i (mem_erase.mp hi).1)]
    rw [t,mul_one]
  next h =>
    push Not at h
    obtain ⟨i,d,b⟩ := h
    rw [prod_eq_zero (mem_erase.mpr ⟨d,mem_univ i⟩)
      (by rw [Matrix.one_apply,ite_eq_right b]),mul_zero]

omit [Fintype I] in
theorem as_embed (v : V) (A : Op I) :
    slot v A = embed (fun x => x v) (fun x u => Function.update x v u) A := by
  ext x y;rw [slot_place];rfl

omit [Fintype I] in
theorem at_loc (v : Site V) (A : Op I) : slot v A = loc v A := as_embed v A

omit [Fintype I] in
theorem at_diag (v : V) (f : I → ℝ) :
    slot v (diagonal f) = diagonal (fun x => f (x v)) := by
  rw [as_embed,(place_law _).diag]

theorem bound_slot (v : V) {C : ℝ} {A : Op I} (b : Bnd A C) :
    Bnd (slot v A) C := by
  rw [as_embed]
  exact (place_law v).bound b

end Bundle
end HH
