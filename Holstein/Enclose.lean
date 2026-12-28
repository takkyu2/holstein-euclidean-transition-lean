module

public import Holstein.Paint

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

def Encloses (D : Finset V) (v : V) (f : V → V) (o : V) :=
  M.Joined (M.seam f) ∧ f v ≠ o ∧ (∀ j, f j ≠ o → M.freeSite D j) ∧
  (M.seam f).Nonempty

theorem surround (s : M.Spans) (thin : M.Thin D) (solid : M.Solid D) (l : M.Pinned D a y x)
    (v : i ∈ D) (t : j ∉ D) (r : M.col (x i) ≠ a) :
    ∃ f o labels, M.Encloses D i f o ∧ M.Painted f labels x := by
  let z := M.shade D a x
  have u : z i ≠ z j := by
    simp only [z,shade,ite_eq_left v,ite_eq_right t]
    exact ink_inj.ne r
  obtain ⟨k,F,b,w⟩ := M.separating s thin (fun _ g => (M.shade_inside l g).1) u
  let f := M.drawer z k
  obtain ⟨labels,c⟩ := M.colors_cut l b
  have h : M.Joined (M.seam f) := by
    rw [show M.seam f = _ from M.exact_cut b]
    exact M.joins _ _
  have d : ∀ u, f u ≠ f j → M.freeSite D u :=
    fun _ p => not_not.mp fun q => p (M.outer_piece l solid q (fun k => t k.1))
  exact ⟨f,f j,labels,⟨h,fun g => w (M.constant_piece b g),d,M.nonempty_cut s b w⟩,c⟩

theorem some_pin (s : M.Spans) (v : i ∈ D) (t : j ∉ D) :
    ∃ u ∈ D, ¬ M.freeSite D u := by
  by_contra! h
  let g := fun u => decide (u ∈ D)
  have b : ∀ e ∈ M.links, g e.1 = g (dst e) := by
    intro e he
    have a : e.1 ∈ D ↔ dst e ∈ D := by
      by_contra k
      have w : e ∈ M.leaves D := mem_filter.mpr ⟨he,k⟩
      exact k ⟨fun q => False.elim ((h _ q).2 ⟨q,e,w,.inl rfl⟩),
        fun q => False.elim ((h _ q).2 ⟨q,e,w,.inr rfl⟩)⟩
    simp only [g,a]
  have e := M.everywhere s b i j
  simp [g,v,t] at e

end Model

end Wall
end HH
