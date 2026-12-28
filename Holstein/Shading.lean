module

public import Holstein.ComponentCut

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

variable {x y : V → S}

def ink : Phase.Color → ℝ
  | .cp => 0
  | .cm => 1
  | .sc => 2

theorem ink_inj : Function.Injective ink := by
  intro a b; cases a <;> cases b <;> norm_num [ink]

def shade (D : Finset V) (a : Phase.Color) (x : V → S) (i : V) :=
  if i ∈ D then ink (M.col (x i)) else ink a

theorem shade_outer (l : M.Pinned D a y x) (g : ¬M.freeSite D i) :
    M.shade D a x i = ink a := by
  rw [shade];split
  · next h => rw [l.2 i (not_not.mp fun e => g ⟨h,e⟩)]
  · rfl

theorem shade_inside (l : M.Pinned D a y x) (h : e ∈ M.bad (M.shade D a x)) :
    e.1 ∈ D ∧ dst e ∈ D := by
  obtain ⟨u,t⟩ := mem_filter.mp h
  have k : e.1 ∈ D ↔ dst e ∈ D := by
    by_contra w
    have b : e ∈ M.leaves D := mem_filter.mpr ⟨u,w⟩
    have f : ¬M.freeSite D e.1 := fun r => r.2 ⟨r.1,e,b,.inl rfl⟩
    have g : ¬M.freeSite D (dst e) := fun r => r.2 ⟨r.1,e,b,.inr rfl⟩
    exact t ((M.shade_outer l f).trans (M.shade_outer l g).symm)
  have j : e.1 ∈ D := by
    by_contra v
    exact t (by simp only [shade,ite_eq_right v,ite_eq_right (mt k.mpr v)])
  exact ⟨j,k.mp j⟩

theorem outer_piece (l : M.Pinned D a y x) (s : M.Solid D)
    {k : V × V} (h : ¬M.freeSite D i) (g : ¬M.freeSite D j) :
    M.drawer (M.shade D a x) k i = M.drawer (M.shade D a x) k j := by
  refine s _ ?_ _ _ h g
  intro e he u t
  apply M.retained_edge he
  intro p
  exact (M.on_part p).2 ((M.shade_outer l u).trans (M.shade_outer l t).symm)

end Model

end Wall
end HH
