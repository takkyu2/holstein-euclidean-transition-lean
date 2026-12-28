module

public import Holstein.JoinSplit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Join

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew

variable {V W X I : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] [DecidableEq I]


theorem slot_L (x : V × X) (A : Op I) :
    rel (cut V W X I) (Bundle.slot (L W x) A) =
      tensor (Bundle.slot x A) (1:Op (W × X → I)) := by
  ext ⟨s,t⟩ ⟨u,v⟩
  simp only [rel_at,slot_place,patch,tensor,of_apply,Matrix.one_apply]
  have p : (∀ i, i ≠ L W x → cut V W X I (s,t) i = cut V W X I (u,v) i) ↔
      (∀ i, i ≠ x → s i = u i) ∧ t=v := by
    constructor
    · intro h
      exact ⟨fun i n => h (L W i) (by simpa [L,Prod.ext_iff] using n),
        funext fun i => h (R V i) (by simp [L,R])⟩
    rintro ⟨h,rfl⟩ ⟨a|b,i⟩ n
    · exact h (a,i) (fun e => n (congrArg (L W) e))
    rfl
  simp only [p,cut_L,ite_and]
  split_ifs <;> simp

theorem slot_R (x : W × X) (A : Op I) :
    rel (cut V W X I) (Bundle.slot (R V x) A) =
      tensor (1:Op (V × X → I)) (Bundle.slot x A) := by
  ext ⟨s,t⟩ ⟨u,v⟩
  simp only [rel_at,slot_place,patch,tensor,of_apply,Matrix.one_apply]
  have p : (∀ i, i ≠ R V x → cut V W X I (s,t) i = cut V W X I (u,v) i) ↔
      s=u ∧ (∀ i, i ≠ x → t i = v i) := by
    constructor
    · intro h
      exact ⟨funext fun i => h (L W i) (by simp [L,R]),
        fun i n => h (R V i) (by simpa [R,Prod.ext_iff] using n)⟩
    rintro ⟨rfl,h⟩ ⟨a|b,i⟩ n
    · rfl
    exact h (b,i) (fun e => n (congrArg (R V) e))
  simp only [p,cut_R,ite_and]
  split_ifs <;> simp

end Join
end HH
