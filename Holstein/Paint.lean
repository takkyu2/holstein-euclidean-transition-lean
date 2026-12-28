module

public import Holstein.Shading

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

variable {k : V × V} {F : V → ℝ}

theorem constant_colors (l : M.Pinned D a y x) (v : M.Gradient (M.shade D a x) k F)
    (u : marked (M.partOf (M.shade D a x) k) i)
    (w : marked (M.partOf (M.shade D a x) k) j)
    (b : M.drawer (M.shade D a x) k i = M.drawer (M.shade D a x) k j) :
    M.col (x i) = M.col (x j) := by
  have in_D {t : V} (h : marked (M.partOf (M.shade D a x) k) t) : t ∈ D := by
    obtain ⟨e,he,he'⟩ := h
    have g := M.shade_inside l (mem_filter.mp he).1
    rcases he' with rfl|rfl
    · exact g.1
    · exact g.2
  have g := M.residual v u w
  rw [M.constant_piece v b,sub_left_inj,shade,ite_eq_left (in_D u),
    shade,ite_eq_left (in_D w)] at g
  exact ink_inj g

theorem colors_cut (l : M.Pinned D a y x) (v : M.Gradient (M.shade D a x) k F) :
    ∃ labels, M.Painted (M.drawer (M.shade D a x) k) labels x := by
  let z := M.shade D a x
  let f := M.drawer z k
  let E := M.partOf z k
  have g (u : V) : ∃ b, ∀ i, marked E i → f i = u → M.col (x i) = b := by
    by_cases h : ∃ i, marked E i ∧ f i = u
    · obtain ⟨j,p,t⟩ := h
      exact ⟨_,fun i r w => M.constant_colors l v r p (w.trans t.symm)⟩
    exact ⟨a,fun i r b => False.elim (h ⟨i,r,b⟩)⟩
  choose labels d using g
  refine ⟨labels,fun e h => ?_⟩
  rw [M.exact_cut v] at h
  have c := (M.on_part h).2
  have u := M.shade_inside l (mem_filter.mp h).1
  rw [shade,ite_eq_left u.1,shade,ite_eq_left u.2] at c
  exact ⟨d _ _ ⟨e,h,.inl rfl⟩ rfl,d _ _ ⟨e,h,.inr rfl⟩ rfl,fun i => c (congrArg ink i)⟩

end Model

end Wall
end HH
