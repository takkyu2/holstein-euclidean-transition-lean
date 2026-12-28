module

public import Holstein.Copies

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Layer

open Matrix Heat Flow Macro

variable {B I : Type}

def flatten (B I : Type) : (B → Spins I) ≃ Spins (B × I) where
  toFun s i := s i.2.1 (i.1,i.2.2)
  invFun t b i := t (i.1,b,i.2)
  left_inv _ := rfl
  right_inv _ := rfl

def internal (b : B) (e : Edge I) : Edge (B × I) := ((b,e.1),b,e.2)

variable [DecidableEq B] [DecidableEq I]

theorem put_group (s : B → Spins I) (b : B) (e : Edge I) (x : Bool × Bool) :
    put (internal b e) (flatten B I s) x =
      flatten B I (Function.update s b (put e (s b) x)) := by
  funext i
  rcases i with ⟨a,d,k⟩
  by_cases h : d=b
  · subst d
    simp [internal,flatten,put,left,right,Function.update_apply]
  · simp [internal,flatten,put,left,right,h]

omit [DecidableEq I] in
theorem nested_update (s t : B → Spins I) (b : B) (u : Spins I) :
    Function.update s b u = t ↔
      Function.update s b (t b) = t ∧ u = t b := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h,rfl⟩;exact h

variable [Fintype B] [Fintype I]

theorem internal_bond (b : B) (e : Edge I) :
    pull (flatten B I) (bond (internal b e) recovery) = inside b (bond e recovery) := by
  ext s t
  have g (u : B → Spins I) : view (internal b e) (flatten B I u) = view e (u b) := rfl
  simp only [pull_app,inside,bond,embed,of_apply,g,put_group,
    (flatten B I).injective.eq_iff]
  simp only [nested_update s t b (put e (s b) (view e (t b))),ite_and]

omit [DecidableEq B] [DecidableEq I] in
theorem group_axis (s : B → Spins I) :
    axial (flatten B I s) = ∑ b, axial (s b) := by
  simp only [axial,Fintype.sum_prod_type,flatten,Equiv.coe_fn_mk]
  rw [sum_comm]

omit [DecidableEq I] in
theorem internal_axis :
    pull (flatten B I) (diagonal axial) = array B (diagonal axial) := by
  have e (b : B) : inside (I:=Spins I) b (diagonal axial) =
      diagonal (fun s => axial (s b)) := (place_law b).diag _
  ext s t
  by_cases h : s = t <;> simp [array,e,Matrix.sum_apply,h,group_axis,
    (flatten B I).injective.eq_iff]

end Layer
end HH
