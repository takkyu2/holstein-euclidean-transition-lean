module

public import Holstein.BundleEntry

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bundle

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]


theorem slot_action (v : V) (A : COp I) (u : (V → I) → ℂ) (x : V → I) :
    (slot v A *ᵥ u) x = (A *ᵥ fun i => u (Function.update x v i)) (x v) := by
  symm
  refine Fintype.sum_of_injective (Function.update x v) ((place_law v).inj x) _ _ ?_ ?_
  · intro y e
    change slot v A x y * u y = 0
    rw [slot_place,ite_eq_right (fun h => e ⟨_,h⟩),zero_mul]
  intro i
  simp only [slot_place,Function.update_self,↓reduceIte]

omit [DecidableEq I] in
theorem refresh (v : V) (f : (V → I) → ℝ) :
    ∑ x, ∑ i, f (Function.update x v i) = (Fintype.card I:ℝ) * ∑ x, f x := by
  let e : ((V → I) × I) ≃ ((V → I) × I) :=
    ⟨fun z => (Function.update z.1 v z.2,z.1 v),fun z => (Function.update z.1 v z.2,z.1 v),
      fun ⟨x,i⟩ => by simp, fun ⟨x,i⟩ => by simp⟩
  simpa [Fintype.sum_prod_type,e,← Finset.mul_sum] using e.sum_comp (fun p => f p.1)

theorem op_slot [Nonempty I] (v : V) {A : COp I} {C : ℝ} (b : OpBound A C) :
    OpBound (slot v A) C := by
  refine ⟨b.1,fun u => ?_⟩
  have h (x : V → I) :
      ∑ i, ‖(slot v A *ᵥ u) (Function.update x v i)‖^2 ≤
        C^2 * ∑ i, ‖u (Function.update x v i)‖^2 := by
    simpa only [squares,slot_action,Function.update_self,Function.update_idem] using
      b.2 (fun i => u (Function.update x v i))
  have r := sum_le_sum (s:=univ) fun x _ => h x
  rw [← Finset.mul_sum,refresh v (fun x => ‖(slot v A *ᵥ u) x‖^2),
    refresh v (fun x => ‖u x‖^2),mul_left_comm] at r
  exact le_of_mul_le_mul_left r (by exact_mod_cast Fintype.card_pos)

theorem op_pack [Nonempty I] {F : V → COp I} {B : V → ℝ} (h : ∀ v, OpBound (F v) (B v)) :
    OpBound (pack F) (∏ v, B v) := by
  suffices ∀ s : Finset V, OpBound (pack (fun v => if v ∈ s then F v else 1)) (∏ v ∈ s, B v) by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [notMem_empty,↓reduceIte,pack_one,prod_empty];exact unit_id.op
  | insert v s d ih =>
    have e := (op_slot v (h v)).mul ih
    rw [slot,pack_mul] at e
    rw [prod_insert d]
    refine Eq.mp (congrArg (fun M => OpBound M _) (congrArg pack ?_)) e
    funext w
    by_cases k : v = w
    · subst w;simp [d]
    simp [k,Ne.symm k]

end Bundle
end HH
