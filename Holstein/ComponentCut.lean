module

public import Holstein.WallPotential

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

variable {z F : V → ℝ} {k : V × V}

def drawer (z : V → ℝ) (k : V × V) := M.regions (M.partOf z k)

theorem constant_piece (v : M.Gradient z k F)
    (h : M.drawer z k i = M.drawer z k j) : F i = F j := by
  refine M.keep_value (E:=M.partOf z k) F ?_ h
  rintro ⟨u,t⟩ a b
  have g := v u t (mem_product.mp a).2
  rw [differential,ite_eq_right b] at g
  exact (sub_eq_zero.mp g).symm

theorem exact_cut (v : M.Gradient z k F) :
    M.seam (M.drawer z k) = M.partOf z k := by
  refine Subset.antisymm (M.subset_seam _) ?_
  rintro ⟨u,t⟩ g
  obtain ⟨h,n⟩ := M.on_part g
  refine mem_filter.mpr ⟨h,fun b => ?_⟩
  have w := v u t (mem_product.mp h).2
  rw [differential,ite_eq_left g] at w
  have l : F u = F (u+t) := M.constant_piece v b
  exact n (show z u = z (u+t) by linarith only [l,w])

theorem nonempty_cut (s : M.Spans) (v : M.Gradient z k F) (l : F i ≠ F j) :
    (M.seam (M.drawer z k)).Nonempty := by
  by_contra a
  have g : ∀ e ∈ M.links, M.drawer z k e.1 = M.drawer z k (dst e) :=
    fun e h => not_not.mp fun r => a ⟨e,mem_filter.mpr ⟨h,r⟩⟩
  exact l (M.constant_piece v (M.everywhere s g i j))

theorem solid_cut (s : M.Spans) (v : M.Gradient z k F)
    (l : F i ≠ F j) (u : V) : M.Solid (patch (M.drawer z k) u) := by
  refine M.solid_component s ?_ (M.nonempty_cut s v l) u
  rw [M.exact_cut v]
  exact M.joins _ _

theorem residual (v : M.Gradient z k F)
    (a : marked (M.partOf z k) i) (b : marked (M.partOf z k) j) :
    z i - F i = z j - F j := by
  refine M.constant_on_marks (M.joins (M.bad z) k) (fun _ h => (M.on_part h).1)
    (fun u => z u-F u) ?_ a b
  rintro ⟨u,t⟩ g h _
  have e := (mem_product.mp g).2
  have w := v u t e
  rw [M.beside (i:=u) h t e (.inl rfl) (.inl rfl)] at w
  change z u-F u = z (u+t)-F (u+t)
  linarith only [w]

end Model

end Wall
end HH
