module

public import Holstein.Pinned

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

variable {x y z u : V → S}

omit [Fintype S] in
theorem painted_at (g : M.Painted f labels x) {i : V} (b : marked (M.seam f) i) :
    M.col (x i) = labels (f i) := by
  obtain ⟨e,h,rfl|rfl⟩ := b
  · exact (g _ h).1
  · exact (g _ h).2.1

omit [Fintype S] in
theorem recolor (g : M.Painted f labels x)
    (v : ∀ i, marked (M.seam f) i → M.col (z i) = M.col (x i)) :
    M.Painted f labels z := by
  intro e h
  rw [v _ ⟨e,h,.inl rfl⟩,v _ ⟨e,h,.inr rfl⟩]
  exact g _ h

def pattern (D : Finset V) (a : Phase.Color) (y : V → S) (f : V → V)
    (labels : V → Phase.Color) (x : V → S) :=
  M.Pinned D a y x ∧ M.Painted f labels x

omit [Fintype S] in
theorem restore {i : V} (g : M.pattern D a y f labels x)
    (b : ∀ j ∈ patch f i, M.freeSite D j) :
    M.pattern D a y f labels z ∧ Same (patch f i)ᶜ z x ↔
      M.Pinned (patch f i) (labels i) x z := by
  constructor
  · rintro ⟨h,t⟩
    refine ⟨t,fun j w => ?_⟩
    obtain ⟨k,l⟩ := M.patch_rim.mp w
    rw [M.painted_at h.2 l,k]
  · intro h
    refine ⟨⟨M.preserve_pins g.1 (fun j k => h.1 j (mem_compl.mpr fun p => k (b j p))),
      M.recolor g.2 ?_⟩,h.1⟩
    intro j v
    by_cases c : f j = i
    · rw [M.painted_at g.2 v,c]
      exact h.2 j (M.patch_rim.mpr ⟨c,v⟩)
    rw [h.1 j (by simp [c])]

omit [Fintype S] [AddCommGroup V] in
theorem same_fixed (D : Finset V) (x y z : V → S) :
    paste D x y = paste D x z ↔ Same Dᶜ y z := by
  rw [paste_iff]
  exact ⟨fun h => h.2.symm,fun h => ⟨Same.refl _ _,h.symm⟩⟩

end Model

end Wall
end HH
