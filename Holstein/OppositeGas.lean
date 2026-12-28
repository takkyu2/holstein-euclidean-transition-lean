module

public import Holstein.OppositeFlip

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}
variable {d N L : ℕ} [NeZero L] [NeZero N]
variable {E : Correction d N L} {u v : ℝ}
variable (p : Meeting c H x y s)
open scoped Classical
open Gas Web
variable {w : ℝ} {b : d ≤ 3} {A : Finset (Z8.Box d L)} {o i j : Z8.Box d L}
    {z : Config d N L} {φ : Z8.Box d L → Bool}
variable {W : Activities d N L}

omit [NeZero N] in
theorem partial_mirror (D : Diagram c b W) (h : v ∈ zone (32*c))
    (g : Web.ConstantOn (grid b L).stars (troubled w z ∪ A) φ)
    (C : Finset (Z8.Box d L)) (q : C ⊆ A) :
    W v (repaint w φ z) C = W v z C := by
  let U := C.filter (fun i => φ i = true)
  let T := C.filter (fun i => ¬φ i = true)
  have a (i) (y : i ∈ C) (j) (k : j ∈ (grid b L).stars i) : φ i = φ j :=
    g i (mem_union_right _ (q y)) _ ((grid b L).center i) _ k
  have r : (grid b L).apart U T := by
    refine disjoint_left.mpr fun j l p => ?_
    obtain ⟨i,u,k⟩ := (grid b L).halo_mem.mp l
    obtain ⟨y,m⟩ := mem_filter.mp u
    exact (mem_filter.mp p).2 ((a _ y _ k).symm.trans m)
  have y : W v (repaint w φ z) T = W v z T := by
    refine D.bound v h _ _ _ fun j p => ?_
    obtain ⟨i,u,k⟩ := (grid b L).halo_mem.mp p
    obtain ⟨m,n⟩ := mem_filter.mp u
    exact ite_eq_right fun e => n ((a _ m _ k).trans e)
  have x : W v (repaint w φ z) U = W v (mirror w N ∘ z) U := by
    refine D.bound v h _ _ _ fun j p => ?_
    obtain ⟨i,u,k⟩ := (grid b L).halo_mem.mp p
    obtain ⟨m,n⟩ := mem_filter.mp u
    exact ite_eq_left ((a _ m _ k).symm.trans n)
  have t : W v (mirror w N ∘ z) = W v z := by
    unfold mirror
    split
    · exact D.exchange _ h _
    exact D.half _ h _
  have j : U ∪ T = C := filter_union_filter_not_eq ..
  rw [← j,(D.gas v h _).factor _ _ r,(D.gas v h z).factor _ _ r,x,t,y]

end Tri
end HH
