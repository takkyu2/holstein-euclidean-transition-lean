module

public import Holstein.WallTwin

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Web

open Phase

open scoped Classical
variable {I V : Type} {R : I → Finset V} {A B C : Finset I} {i j k : V} {a : I}

def ConstantOn (R : I → Finset V) (A : Finset I) (f : V → Bool) :=
  ∀ a ∈ A, ∀ i ∈ R a, ∀ j ∈ R a, f i = f j

def Reach (R : I → Finset V) (A : Finset I) (i j : V) :=
  ∀ f : V → Bool, ConstantOn R A f → f i = f j

theorem stay (R : I → Finset V) (A : Finset I) (i : V) :
    Reach R A i i := fun _ _ => rfl

theorem Reach.rev (h : Reach R A i j) : Reach R A j i := fun _ b => (h _ b).symm

theorem Reach.then_step (h : Reach R A i j) (g : Reach R A j k) :
    Reach R A i k := fun _ b => (h _ b).trans (g _ b)

theorem edge (h : a ∈ A) (u : i ∈ R a) (v : j ∈ R a) :
    Reach R A i j := fun _ b => b a h i u j v

def flag (R : I → Finset V) (A : Finset I) (j i : V) := decide (Reach R A i j)

theorem flag_on (R : I → Finset V) (A : Finset I) (j : V) :
    ConstantOn R A (flag R A j) := by
  intro a h i m k n
  have e := edge h m n
  rw [flag,flag,decide_eq_decide]
  exact ⟨e.rev.then_step,e.then_step⟩

theorem touches (h : Reach R A i j) (l : i ≠ j) : ∃ a ∈ A, i ∈ R a := by
  by_contra! q
  have b : ConstantOn R A (fun x => decide (x=i)) := by
    intro a r k v z w
    simp [show k ≠ i from fun e => q a r (e ▸ v),show z ≠ i from fun e => q a r (e ▸ w)]
  simpa [Ne.symm l] using h _ b

end Wall.Web
end HH
