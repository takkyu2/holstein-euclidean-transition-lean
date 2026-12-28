module

public import Holstein.GroveJoint

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Grove

open scoped ENNReal
open Period Z8 Wave Glow Globe
variable {d L r R N : ℕ} {x y z : Sites d L} {i j : Fin d}
    {A B C D : Finset (Roads d L)} {S T : Finset (Finset (Roads d L))}
    {U V : Glow.Field d L → ℝ} {F G H : Glow.Field d L}
    {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}
    {l o : List (Sites d L)} {k m δ s t : ℝ}
variable [NeZero L] {M M' : Finset (Sites d L)}

def Safe (S : Finset (Finset (Roads d L))) (M : Finset (Sites d L)) :=
  ∀ B ∈ S, ∃ z r, B ⊆ box z r ∧ 2*r+1 < L ∧ ∀ x ∈ M, 4*r < sep z x

omit [NeZero L] in
theorem Safe.sub (e : Safe S M) (p : M' ⊆ M) : Safe S M' := by
  intro A h
  obtain ⟨z,r,q,t,u⟩ := e A h
  exact ⟨z,r,q,t,fun _ a => u _ (p a)⟩

omit [NeZero L] in
theorem Safe.insert (e : Safe S M) (b : A ⊆ box z r) (t : 2*r+1 < L)
    (h : ∀ x ∈ M, 4*r < sep z x) : Safe (insert A S) M := by
  intro B g
  rcases mem_insert.mp g with rfl|v
  · exact ⟨z,r,b,t,h⟩
  exact e B v

theorem Safe.accept (e : Safe S M) (a : ∀ x ∉ M, ∀ i j, curl F x i j = 0) : F ∈ joint S := by
  intro B h
  obtain ⟨z,r,q,t,u⟩ := e B h
  apply flat_le q
  refine Loop.in_flat t fun i j x v => a x (fun g => ?_) i j
  have b := u x g
  rw [Loop.reverse] at b
  omega

theorem Safe.bound (e : Safe S M) (p : z ∈ M) (r : ℕ) :
    close S (box z r) ⊆ box z (2*r) := by
  intro f h
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases close_mem.mp h with g|⟨B,b,j,w⟩
  · exact (mem_filter.mp g).2.trans (by omega)
  obtain ⟨y,n,q,_,u⟩ := e B b
  obtain ⟨v,t,a⟩ := not_disjoint_iff.mp j
  have i := (mem_filter.mp (q w)).2
  have l := (mem_filter.mp (q t)).2
  have m := (mem_filter.mp a).2
  have o := Loop.triangle y v.1 z
  rw [Loop.reverse y v.1] at o
  have k := Loop.triangle f.1 y z
  specialize u z p
  omega

end Grove
end HH
