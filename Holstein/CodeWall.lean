module

public import Holstein.Neighbors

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

open Phase

abbrev Stamp (V : Type) := (V × V) × Color × Color
def stamp (f : V → V) (b : V → Color) (e : V × V) : Stamp V :=
  (e,b (f e.1),b (f (dst e)))
def code (f : V → V) (b : V → Color) :=
  (M.seam f).image (stamp f b)
def records (T : Finset (Stamp V)) (x : V → S) :=
  ∀ u ∈ T, M.col (x u.1.1) = u.2.1 ∧ M.col (x (dst u.1)) = u.2.2 ∧ u.2.1 ≠ u.2.2
def more (u : Stamp V) := M.along u.1 ×ˢ (univ : Finset (Color × Color))

omit [Fintype V] in
theorem more_bound (d : M.dirs.card ≤ 3) (u : Stamp V) :
    (M.more u).card ≤ 1404 := by
  have c : Fintype.card Color = 3 := by decide
  rw [more,card_product,card_univ,Fintype.card_prod,c]
  have h := M.along_bound d u.1
  omega

variable (f : V → V) (b : V → Color)

theorem code_card : (M.code f b).card = (M.seam f).card :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

theorem recorded (x : V → S) :
    M.records (M.code f b) x ↔ M.Painted f b x := by
  constructor
  · intro g e h
    have v := g _ (mem_image_of_mem _ h)
    simp only [stamp] at v
    exact ⟨v.1,v.2.1,by rw [v.1,v.2.1];exact v.2.2⟩
  · intro g u h
    obtain ⟨e,p,rfl⟩ := mem_image.mp h
    obtain ⟨l,k,m⟩ := g _ p
    exact ⟨l,k,by rw [l,k] at m; exact m⟩

theorem grow_code (h : M.Joined (M.seam f)) : Grows M.more (M.code f b) := by
  intro A s u e
  obtain ⟨x,g⟩ := u
  obtain ⟨r,w,rfl⟩ := mem_image.mp (s g)
  by_contra k
  apply e
  apply Subset.antisymm s
  intro y t
  obtain ⟨l,d,rfl⟩ := mem_image.mp t
  have a (p q) (hp : p ∈ M.seam f) (hq : q ∈ M.seam f)
      (m : M.touch p q) (v : stamp f b p ∈ A) : stamp f b q ∈ A := by
    by_contra z
    exact k ⟨_,v,_,mem_image_of_mem _ hq,z,
      mem_product.mpr ⟨M.touches_in (mem_filter.mp hq).1 m,mem_univ _⟩,
      mem_product.mpr ⟨M.touches_in (mem_filter.mp hp).1 (M.touch_sym m),mem_univ _⟩⟩
  have o := h r w l d (fun t => decide (stamp f b t ∈ A)) (fun p hp q hq j =>
    by simp only [decide_eq_decide];exact ⟨a _ _ hp hq j,a _ _ hq hp (M.touch_sym j)⟩)
  simpa [g] using o

end Model

end Wall
end HH
