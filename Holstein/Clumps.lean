module

public import Holstein.Region

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (M : Model V S) {A D : Finset V} {a : Phase.Color}
    {B E : Finset (V × V)} {i j : V} {e e' : V × V}
open scoped Classical

def touch (e e' : V × V) :=
  ∃ i j, touches e i ∧ touches e' j ∧ (i = j ∨ M.adjacent i j)

def clumpLink (B : Finset (V × V)) (e e' : V × V) :=
  e ∈ B ∧ e' ∈ B ∧ M.touch e e'

def clump (B : Finset (V × V)) (k : V × V) :=
  B.filter fun e => rep (M.clumpLink B) e = k

def Joined (E : Finset (V × V)) :=
  ∀ k ∈ E, ∀ l ∈ E, ∀ {Y : Type} (g : V × V → Y),
    (∀ u ∈ E, ∀ v ∈ E, M.touch u v → g u = g v) → g k = g l

omit [DecidableEq V] in
theorem touch_sym (g : M.touch e e') : M.touch e' e := by
  obtain ⟨i,j,s,t,h|⟨u,v,h,l⟩⟩ := g
  · exact ⟨j,i,t,s,.inl h.symm⟩
  · exact ⟨j,i,t,s,.inr ⟨u,v,l,h⟩⟩

theorem joins (B : Finset (V × V)) (k : V × V) : M.Joined (M.clump B k) := by
  intro e h g j Y f l
  refine rep_constant (E:=M.clumpLink B) (k:=k) (mem_filter.mp h).2 (mem_filter.mp j).2 f ?_
  intro u v a b c
  exact l _ (mem_filter.mpr ⟨c.1,a⟩) _ (mem_filter.mpr ⟨c.2.1,b⟩) c.2.2

theorem clump_closed (B : Finset (V × V)) (k : V × V)
    (h : e ∈ M.clump B k) (g : e' ∈ B) (p : M.touch e e') : e' ∈ M.clump B k := by
  obtain ⟨b,d⟩ := mem_filter.mp h
  have j : M.clumpLink B e e' := ⟨b,g,p⟩
  exact mem_filter.mpr ⟨g,(rep_link j).symm.trans d⟩

end Model

end Wall
end HH
