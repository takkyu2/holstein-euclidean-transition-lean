module

public import Holstein.FiberBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] [Fintype S]
variable (M : Model V S) {A D : Finset V} {a : Phase.Color}
    {δ η K R w : ℝ} {p q : Dist (V → S)}

open scoped Classical

variable {f : V → V} {o : V} {labels : V → Phase.Color}

def touches (e : V × V) (i : V) := e.1 = i ∨ dst e = i
def adjacent (u v : V) := ∃ e ∈ M.links, touches e u ∧ touches e v
def marked (E : Finset (V × V)) (i : V) := ∃ e ∈ E, touches e i
def rim (D : Finset V) (i : V) := i ∈ D ∧ marked (M.leaves D) i
def freeSite (D : Finset V) (i : V) := i ∈ D ∧ ¬ M.rim D i

def Pinned (D : Finset V) (a : Phase.Color) (y x : V → S) :=
  Same Dᶜ x y ∧ ∀ i, M.rim D i → M.col (x i) = a

def Limited (D : Finset V) (δ : ℝ) :=
  ∀ a y, ∀ h : ∃ x, M.Pinned D a y x,
    M.Concentrated D a δ (boltz (M.energy univ) (M.Pinned D a y) h)

omit [Fintype S] in
theorem preserve_pins {x y z : V → S} (p : M.Pinned D a y x)
    (e : ∀ i, ¬M.freeSite D i → z i = x i) : M.Pinned D a y z := by
  refine ⟨fun i hi => ?_,fun i hi => ?_⟩
  · exact (e i (fun u => (mem_compl.mp hi) u.1)).trans (p.1 i hi)
  · rw [e i (fun u => u.2 hi)]
    exact p.2 i hi

omit [Fintype S] in
theorem patch_rim {i j : V} : M.rim (patch f i) j ↔
    f j = i ∧ marked (M.seam f) j := by
  rw [rim,mem_patch]
  refine and_congr_right fun b => ?_
  constructor <;> rintro ⟨e,v,u⟩ <;> obtain ⟨e',l⟩ := mem_filter.mp v
  · refine ⟨e,mem_filter.mpr ⟨e',?_⟩,u⟩
    simp only [mem_patch] at l
    exact fun t => by rw [t] at l;simp at l
  · refine ⟨e,mem_filter.mpr ⟨e',?_⟩,u⟩
    simp only [mem_patch]
    rcases u with rfl|rfl <;> grind

end Model

end Wall
end HH
