module

public import Holstein.Patches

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

omit [DecidableEq V] in
theorem constant_on_marks (c : M.Joined E) (u : E ⊆ M.links)
    {Y : Type} (g : V → Y) (h : ∀ e ∈ M.links, marked E e.1 → marked E (dst e) →
      g e.1 = g (dst e)) (a : marked E i) (b : marked E j) : g i = g j := by
  have l : ∀ x y, marked E x → marked E y → M.adjacent x y → g x = g y := by
    rintro x y r s ⟨t,v,w,z⟩
    rcases w with rfl|rfl <;> rcases z with rfl|rfl
    · rfl
    · exact h _ v r s
    · exact (h _ v s r).symm
    · rfl
  have q : ∀ t ∈ E, ∀ x, touches t x → g t.1 = g x := by
    rintro t k x a
    exact l _ _ ⟨_,k,.inl rfl⟩ ⟨_,k,a⟩ ⟨_,u k,.inl rfl,a⟩
  obtain ⟨t,v,w⟩ := a
  obtain ⟨t',v',w'⟩ := b
  refine (q _ v _ w).symm.trans ((c t v t' v' (fun e => g e.1) ?_).trans (q _ v' _ w'))
  rintro d hd r hr ⟨x,y,b,e,k⟩
  refine (q _ hd _ b).trans (Eq.trans ?_ (q _ hr _ e).symm)
  exact k.elim (congrArg g) (l x y ⟨_,hd,b⟩ ⟨_,hr,e⟩)

theorem covered (f : V → V) (v : V) (h : marked (M.seam f) i) :
    ¬ M.freeSite (patch f v) i := by
  exact fun g => g.2 (M.patch_rim.mpr ⟨(mem_patch ..).mp g.1,h⟩)

theorem solid_component (z : M.Spans) {f : V → V}
    (c : M.Joined (M.seam f)) (ne : (M.seam f).Nonempty) (v : V) :
    M.Solid (patch f v) := by
  intro g k
  obtain ⟨e,b⟩ := ne
  have i : marked (M.seam f) e.1 := ⟨_,b,.inl rfl⟩
  have h (x : V) (a : marked (M.seam f) x) : g x = g e.1 :=
    M.constant_on_marks c (filter_subset ..) g
      (fun _ w u t => k _ w (M.covered _ _ u) (M.covered _ _ t)) a i
  let q := fun j => if f j = v then g e.1 else g j
  have a (j : V) (r : ¬ M.freeSite (patch f v) j) : g j = q j := by
    unfold q
    split
    · next w =>
        have u : j ∈ patch f v := (mem_patch ..).mpr w
        exact h j (M.patch_rim.mp (not_not.mp fun t => r ⟨u,t⟩)).2
    · rfl
  have u (t : V × V) (ht : t ∈ M.links) : q t.1 = q (dst t) := by
    by_cases p : f t.1 = f (dst t)
    · unfold q
      rw [p]
      split
      · rfl
      · next w =>
          exact k _ ht (fun s => w (p.symm.trans ((mem_patch ..).mp s.1)))
            (fun s => w ((mem_patch ..).mp s.1))
    · have y : t ∈ M.seam f := mem_filter.mpr ⟨ht,p⟩
      simp [q,h _ ⟨_,y,.inl rfl⟩,h _ ⟨_,y,.inr rfl⟩]
  exact fun x y r s => (a x r).trans ((M.everywhere z u x y).trans (a y s).symm)

end Model

end Wall
end HH
