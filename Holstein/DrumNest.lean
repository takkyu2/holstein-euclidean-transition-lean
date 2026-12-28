module

public import Holstein.DrumBand

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Period Z8 Glow Globe
variable {L r R n m : ℕ} [NeZero L] {a x y z v w : Sites 2 L} {i : Fin 2}
    {A B : Finset (Roads 2 L)} {F G D : Glow.Field 2 L} {f g : Sites 2 L → ℝ}
    {l j o : List (Sites 2 L)} {X Y : Finset (Sites 2 L)}
    {U V : Glow.Field 2 L → ℝ} {h : Glow.Field 2 L → ℂ} {k t s : ℝ}
open Grove
variable {p : List (Token 2 L)} {b : ℕ} {α γ : Token 2 L} {S : Finset (Finset (Roads 2 L))}

open Wave

set_option exponentiation.threshold 2048 in
theorem reach_inside (n : ℕ) : reach (16*outer n) ≤ outer (n+1) := by
  rw [outer_step]
  have := outer_one n
  norm_num [reach]
  omega

theorem inner_shift (u : Shifts L (n+1)) {v w : Sites 2 L}
    (h : sep w (v+u.val) ≤ reach (16*outer n)) : sep w v ≤ 3*outer (n+1) := by
  have t := Loop.triangle w (v+u.val) v
  have a := moved v u
  have := reach_inside n;omega

theorem Spaced.clearance (p : Spaced x y (n+1)) (u : Shifts L (n+1)) :
    Clearance (band (n+1) x y) (x+u.val) (y+u.val) (16*outer n) := by
  have h := outer_gap n
  have e := outer_one n
  have l := p.large
  have g := p.gap
  have := reach_inside n
  exact ⟨by omega,by omega,by rw [parallel];omega,
    fun _ v => in_band.mpr (Or.inl (inner_shift u v)),
    fun _ v => in_band.mpr (Or.inr (inner_shift u v))⟩

omit [NeZero L] in
theorem Spaced.wide (p : Spaced x y (n+1)) :
    Clearance (Loop.cube x (reach (16*outer (n+1))) ∪
      Loop.cube y (reach (16*outer (n+1)))).toList x y (16*outer (n+1)) := by
  have g := p.gap
  have := outer_one (n+1)
  exact ⟨by omega,(span_buffer _).1.trans_le (p.sep.trans (sep_bound ..)),by omega,
    fun _ v => mem_toList.mpr (mem_union_left _ (Loop.in_cube.mpr v)),
    fun _ v => mem_toList.mpr (mem_union_right _ (Loop.in_cube.mpr v))⟩

theorem band_sub (x y : Sites 2 L) (u : Shifts L (n+1)) :
    band n (x+u.val) (y+u.val) ⊆ band (n+1) x y := by
  intro w h
  rw [in_band]
  have a : 3*outer n ≤ reach (16*outer n) := by unfold reach;omega
  exact (in_band_le h).imp (fun b => inner_shift u (b.trans a)) (fun b => inner_shift u (b.trans a))

theorem sub_perm (p : l.Nodup) (q : j.Nodup) (e : l ⊆ j) :
    ∃ o : List (Sites 2 L), (poles j).Perm (poles o ++ poles l) := by
  let o := (j.toFinset \ l.toFinset).toList
  have h : o.Disjoint l := by
    rw [List.disjoint_left]
    intro a i
    simp [o] at i;exact i.2
  refine ⟨o,?_⟩
  unfold poles
  rw [← List.map_append]
  apply List.Perm.map
  refine (List.perm_ext_iff_of_nodup q (List.Nodup.append (nodup_toList _) p h)).2 ?_
  intro x
  by_cases a : x ∈ l
  · simp [a,e a]
  simp [a]

end Drum
end HH
