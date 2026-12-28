module

public import Holstein.BoundaryLaw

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

omit [Fintype S] in
theorem area_flip (D : Finset V) : M.area Dᶜ = M.area D := by
  have e : M.leaves Dᶜ = M.leaves D := by
    ext i; simp [leaves,not_iff_not]
  rw [area,e,area]

omit [Fintype S] in
theorem by_edge (D : Finset V) (f : V × V → ℝ) :
    (∑ e ∈ M.links, f e) =
    (∑ e ∈ M.inner D, f e) + (∑ e ∈ M.inner Dᶜ, f e) + ∑ e ∈ M.leaves D, f e := by
  simp only [inner,leaves,sum_filter,← sum_add_distrib,mem_compl]
  exact sum_congr rfl fun e _ => by split_ifs <;> grind

omit [Fintype S] in
theorem by_site (D : Finset V) (x : V → S) :
    M.bodies univ x = M.bodies D x + M.bodies Dᶜ x :=
  (sum_add_sum_compl D _).symm

omit [Fintype S] in
theorem whole (D : Finset V) (x : V → S) :
    M.energy univ x = M.energy D x + M.energy Dᶜ x -
      ∑ e ∈ M.leaves D, M.expense x e := by
  rw [energy,full_inner,M.by_edge D,M.by_site D]
  unfold energy;ring

omit [Fintype S] in
theorem compare_inside (h : M.collar η) {x y : V → S} (e : Same D x y) :
    M.energy D x ≤ M.energy D y + η * M.area D := by
  have t : (∑ u ∈ M.inner D, M.expense x u) = ∑ u ∈ M.inner D, M.expense y u := by
    refine sum_congr rfl fun i hi => ?_
    have a := (mem_filter.mp hi).2
    rw [expense,expense,e _ a.1,e _ a.2]
  rw [energy,energy,t]
  linarith only [h _ _ _ e]

omit [Fintype S] in
theorem pasted (h : M.collar η) (D : Finset V) (x y : V → S) :
    M.energy D x + M.energy Dᶜ y ≤
      M.energy univ (paste D x y) +
        (∑ e ∈ M.leaves D, M.expense (paste D x y) e) + 2*η*M.area D := by
  have i := M.compare_inside h (paste_in D x y).symm
  have j := M.compare_inside h (paste_out D x y).symm
  rw [M.area_flip] at j
  rw [M.whole D]
  linarith only [i,j]

end Model

end Wall
end HH
