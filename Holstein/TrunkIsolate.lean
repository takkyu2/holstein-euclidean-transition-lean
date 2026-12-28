module

public import Holstein.TrunkLoad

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
variable [NeZero L] {i j : Fin d} {F : Glow.Field d L} {q : Loop.Tile d L ℤ}
variable {k : ℝ} {p : List (Finset (Sites d L))} {u : Loop.Chain d L ℤ}
    {G : Glow.Field d L}

omit [NeZero L] in
theorem marks_trim (q : Loop.Tile d L ℤ) (X : Finset (Sites d L)) :
    Loop.marks (Loop.trim q X) ⊆ X := by
  intro x h
  by_contra j
  simp [Loop.marks,Loop.trim_at,j] at h

omit [NeZero L] in
theorem total_trim (w : Loop.marks q ⊆ X) : Loop.trim q X = q := by
  funext i j x
  by_cases h : x ∈ X
  · simp [Loop.trim,h]
  simp [Loop.trim,h,Loop.zero_off (mt (@w x) h)]

theorem Ready.closed (g : Ready b (load q) (neutral q) X A)
    (h : 3 ≤ L) (t : Loop.Closed (Loop.trim q X)) : Loop.Closed (Loop.trim q A) := by
  obtain ⟨z,a⟩ := g.live
  let r := outer (rank b (load q) A)
  have y := rank_pos b (load q) A
  have k : 4 ≤ r := by
    have p := outer_space y
    simpa [r,outer] using p
  have j (x : Sites d L) (e : x ∈ A) : sep x z ≤ r :=
    ((rank_ok b (load q) A).1 x e z a).trans (dim_outer _)
  have f (x : Sites d L) (u : x ∈ X) (i : x ∉ A) : 4*r < sep x z := by
    rw [Loop.reverse]
    exact g.gap z a x u i
  have e : Loop.trim (Loop.trim q X) (Loop.cube z (3*r)) = Loop.trim q A := by
    funext i m x
    by_cases p : x ∈ A
    · have w := j x p
      simp [Loop.trim,Loop.in_cube,p,g.sub p,show sep x z ≤ 3*r by omega]
    by_cases v : x ∈ X
    · have w := f _ v p
      simp [Loop.trim,Loop.in_cube,p,show ¬sep x z ≤ 3*r by omega]
    simp [Loop.trim,v,p]
  rw [← e]
  refine Loop.trim_closed h t fun x u => ?_
  by_cases w : x ∈ A
  · left;have := j x w;omega
  right;have := f _ (marks_trim _ _ u) w;omega

end Trunk
end HH
