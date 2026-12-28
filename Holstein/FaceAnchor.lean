module

public import Holstein.FaceExit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {d L : ℕ} [NeZero L] {S : Type}
variable (M : Model (Z8.Box d L) S) {i j : Z8.Box d L} {B E : Finset (Z8.Box d L × Z8.Box d L)}

theorem interior_off {f : Z8.Box d L → Z8.Box d L} {a : Z8.Box d L}
    (u : M.dirs = axes d L)
    (h : ∀ e ∈ M.seam f, e.1 ∈ shiftedBox a ∧ dst e ∈ shiftedBox a)
    (x : Z8.Box d L) (p : f x ≠ f a) : M.freeSite (shiftedBox a) x := by
  have g : x ∈ shiftedBox a := not_not.mp fun t => p (M.same_off u h t)
  refine ⟨g,?_⟩
  rintro ⟨-,⟨v,t⟩,w,b|b⟩ <;> obtain ⟨m,n⟩ := mem_filter.mp w <;>
    have l := (mem_product.mp m).2
  · change v = x at b
    subst x
    have r : v+t ∉ shiftedBox a := fun z => n (iff_of_true g z)
    exact p ((M.edge_off h l (.inr r)).trans (M.same_off u h r))
  · change v+t = x at b
    subst x
    have r : v ∉ shiftedBox a := fun z => n (iff_of_true z g)
    exact p ((M.edge_off h l (.inl r)).symm.trans (M.same_off u h r))

def rays (i j t : Z8.Box d L) (k : ℕ) :=
  ((range k).image fun n => (i+n • t,t)) ∪ ((range k).image fun n => (j+n • t,t))

theorem near_face {f : Z8.Box d L → Z8.Box d L} {t r : Z8.Box d L}
    (u : M.dirs = axes d L) (l : M.Lane (openBox d L) t r)
    (small : 2*(M.seam f).card < L) (g : M.Joined (M.seam f))
    (ne : (M.seam f).Nonempty) (v : f i ≠ f j) :
    ∃ e ∈ rays i j t (M.seam f).card, e ∈ M.seam f := by
  obtain ⟨a,h⟩ := clear_faces small
  have z := M.interior_off u h
  have w := M.shifted_lane a l
  by_cases b : f i = f a
  · have s : f j ≠ f a := fun d => v (b.trans d.symm)
    obtain ⟨n,y,k⟩ := M.anchor ⟨g,s,z,ne⟩ w
    exact ⟨_,mem_union.mpr (.inr (mem_image.mpr ⟨n,mem_range.mpr y,rfl⟩)),k⟩
  obtain ⟨n,y,k⟩ := M.anchor ⟨g,b,z,ne⟩ w
  exact ⟨_,mem_union.mpr (.inl (mem_image.mpr ⟨n,mem_range.mpr y,rfl⟩)),k⟩

end Wall.Model
end HH
