module

public import Holstein.CodeWall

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

def starts (v t : V) (k : ℕ) : Finset (Stamp V) :=
  ((range k).image fun n => (v+n • t,t)) ×ˢ (univ : Finset (Color × Color))

def catalog (v t : V) (k : ℕ) := rooted M.more (starts v t k) k

omit [Fintype V] in
theorem catalog_bound (g : M.dirs.card ≤ 3) (v t : V) (k : ℕ) :
    (M.catalog v t k).card ≤ k*9*1404^(2*(k-1)) := by
  apply (rooted_bound M.more (M.more_bound g) _ k).trans
  have c : Fintype.card Color = 3 := by decide
  rw [starts,card_product,card_univ,Fintype.card_prod,c,show 3*3 = 9 by rfl]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_image_le.trans_eq (card_range _)))

theorem indexed {f : V → V} {o t r : V} (h : M.Encloses D i f o) (z : M.Lane D t r)
    (labels : V → Color) : M.code f labels ∈ M.catalog i t (M.seam f).card := by
  obtain ⟨n,g,u⟩ := M.anchor h z
  have l : stamp f labels (i+n • t,t) ∈ starts i t (M.seam f).card :=
    mem_product.mpr ⟨mem_image.mpr ⟨n,mem_range.mpr g,rfl⟩,mem_univ _⟩
  refine mem_biUnion.mpr ⟨_,l,?_⟩
  have p := tour M.more (M.grow_code f labels h.1)
    (show stamp f labels (i+n • t,t) ∈ M.code f labels from mem_image_of_mem _ u)
  rwa [M.code_card] at p

end Model

end Wall
end HH
