module

public import Holstein.Clumps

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

def roads (E : Finset (V × V)) (u v : V) :=
  ∃ e ∈ M.links, e ∉ E ∧ e.1 = u ∧ dst e = v

def regions (E : Finset (V × V)) := rep (M.roads E)

omit [DecidableEq V] in
theorem retained_edge (h : e ∈ M.links) (b : e ∉ E) :
    M.regions E e.1 = M.regions E (dst e) :=
  rep_link (show M.roads E e.1 (dst e) from ⟨e,h,b,rfl,rfl⟩)

omit [DecidableEq V] in
theorem keep_value {Y : Type} (g : V → Y)
    (h : ∀ e ∈ M.links, e ∉ E → g e.1 = g (dst e))
    (w : M.regions E i = M.regions E j) : g i = g j := by
  refine (rep_iff (M.roads E) i j).mp w Y g ?_
  rintro _ _ ⟨e,a,b,rfl,rfl⟩
  exact h e a b

theorem subset_seam (E : Finset (V × V)) : M.seam (M.regions E) ⊆ E := by
  intro e he
  obtain ⟨b,g⟩ := mem_filter.mp he
  exact not_not.mp fun z => g (M.retained_edge b z)

def Solid (D : Finset V) :=
  ∀ (g : V → V), (∀ e ∈ M.links, ¬M.freeSite D e.1 → ¬M.freeSite D (dst e) →
    g e.1 = g (dst e)) →
  ∀ i j, ¬M.freeSite D i → ¬M.freeSite D j → g i = g j

def Spans :=
  ∀ P : V → Prop, P 0 → (∀ x t, t ∈ M.dirs → P x → P (x+t)) → ∀ v, P v

omit [DecidableEq V] in
theorem everywhere (z : M.Spans) {Y : Type} {g : V → Y}
    (h : ∀ e ∈ M.links, g e.1 = g (dst e)) (x y : V) : g x = g y := by
  have v : ∀ x, g x = g 0 :=
    z _ rfl fun i t ht hi => (h (i,t) (mem_product.mpr ⟨mem_univ _,ht⟩)).symm.trans hi
  exact (v x).trans (v y).symm

end Model

end Wall
end HH
