module

public import Holstein.TrunkWalk

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r s D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable [NeZero L]

abbrev State (d L : ℕ) := Sites d L × Finset (Sites d L)

open scoped Classical in
def atlas (x : Sites d L) (n : ℕ) : Finset (State d L) :=
  univ.filter fun p => ∃ m r, Walk x p.1 p.2 m r ∧ m+r ≤ n

omit [NeZero L] in
theorem atlas_iff {v : State d L} :
    v ∈ atlas x n ↔ ∃ m r, Walk x v.1 v.2 m r ∧ m+r ≤ n := by
  classical
  simp [atlas]

omit [NeZero L] in
theorem atlas_zero (x : Sites d L) : atlas x 0 = {(x,{x})} := by
  ext ⟨y,A⟩
  rw [atlas_iff,mem_singleton]
  constructor
  · rintro ⟨m,r,t,h⟩
    change Walk x y A m r at t
    cases t with
    | stand => rfl
    | step => omega
  rintro r
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
  exact ⟨0,0,Walk.stand,le_rfl⟩

def rangeTo (p : State d L) (r : ℕ) : Finset (State d L) :=
  (Loop.cube p.1 (4*outer r)).image fun y => (y,insert y p.2)

theorem range_mem (A : Finset (Sites d L)) (h : jump (sep x y) ≤ r) :
    (y,insert y A) ∈ rangeTo (x,A) r :=
  mem_image.mpr ⟨y,Loop.in_cube.mpr (by rw [Loop.reverse];exact jump_le.mp h),rfl⟩

theorem atlas_next (x : Sites d L) (n : ℕ) :
    atlas x (n+1) ⊆ (range (n+1)).biUnion fun r =>
      (atlas x (n-r)).biUnion fun p => rangeTo p r := by
  rintro ⟨y,A⟩ h
  obtain ⟨m,r,t,e⟩ := atlas_iff.mp h
  change Walk x y A m r at t
  cases t with
  | stand =>
    have a := range_mem (x:=x) (y:=x) {x} (r:=0) (jump_le.mpr (by simp [sep_self]))
    rw [insert_eq_of_mem (mem_singleton_self _)] at a
    exact mem_biUnion.mpr ⟨0,mem_range.mpr (by omega),mem_biUnion.mpr
      ⟨(x,{x}),atlas_iff.mpr ⟨0,0,Walk.stand,by omega⟩,a⟩⟩
  | @step z y A m p r t' u =>
    exact mem_biUnion.mpr ⟨r,mem_range.mpr (by omega),mem_biUnion.mpr
      ⟨(z,A),atlas_iff.mpr ⟨m,p,t',by omega⟩,range_mem _ u⟩⟩

end Trunk
end HH
