module

public import Holstein.PinLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

variable {X : Type}

def GraphEq (E : X → X → Prop) (i j : X) :=
  ∀ (Y : Type) (g : X → Y), (∀ u v, E u v → g u = g v) → g i = g j

def classes (E : X → X → Prop) : Setoid X where
  r := GraphEq E
  iseqv := ⟨fun _ _ _ _ => rfl,fun h Y g p => (h Y g p).symm,
    fun h k Y g p => (h Y g p).trans (k Y g p)⟩

def rep (E : X → X → Prop) (i : X) : X := (Quotient.mk (classes E) i).out

theorem rep_iff (E : X → X → Prop) (i j : X) : rep E i = rep E j ↔ GraphEq E i j := by
  constructor
  · intro h
    apply (show (Quotient.mk (classes E) i = Quotient.mk (classes E) j) → GraphEq E i j from
      Quotient.exact (s:=classes E) (a:=i) (b:=j))
    exact (Quotient.out_eq _).symm.trans
      ((congrArg (Quotient.mk (classes E)) h).trans (Quotient.out_eq _))
  · exact fun h => congrArg Quotient.out (Quotient.sound (s:=classes E) h)

theorem rep_link {E : X → X → Prop} {i j : X} (g : E i j) : rep E i = rep E j :=
  (rep_iff ..).mpr fun _ _ h => h i j g

theorem rep_constant {E : X → X → Prop} {i j k : X} (a : rep E i = k)
    (b : rep E j = k) {Y : Type} (f : X → Y)
    (p : ∀ u v, rep E u = k → rep E v = k → E u v → f u = f v) : f i = f j := by
  classical
  let g := fun u => if rep E u = k then f u else f i
  have h (u v : X) (e : E u v) : g u = g v := by
    by_cases q : rep E v = k
    · have l := (rep_link e).trans q
      simpa only [g,ite_eq_left l,ite_eq_left q] using p u v l q e
    · simp [g,rep_link e,q]
  simpa only [g,ite_eq_left a,ite_eq_left b] using
    (rep_iff E i j).mp (a.trans b.symm) _ g h

end Wall
end HH
