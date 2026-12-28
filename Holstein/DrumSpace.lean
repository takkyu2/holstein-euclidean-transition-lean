module

public import Holstein.DrumTune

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

def Spaced (x y : Sites 2 L) (n : ℕ) :=
  n = 0 ∨ reachRatio*outer n ≤ sep x y

theorem span_buffer (n : ℕ) : 4*reach (16*outer n) < reachRatio*outer n ∧
    1024*outer n < reachRatio*outer n := by
  have := outer_one n
  norm_num [reach,reachRatio]
  omega

omit [NeZero L] in
theorem Spaced.sep (p : Spaced x y (n+1)) : reachRatio*outer (n+1) ≤ Z8.sep x y :=
  p.resolve_left (by omega)

omit [NeZero L] in
theorem Spaced.gap (p : Spaced x y (n+1)) : 1024*outer (n+1) < Z8.sep x y :=
  (span_buffer _).2.trans_le p.sep

omit [NeZero L] in
theorem Spaced.large (p : Spaced x y (n+1)) : 1024*outer (n+1) < L :=
  p.gap.trans_le (sep_bound ..)

theorem Spaced.down (p : Spaced x y (n+1)) (v : Sites 2 L) : Spaced (x+v) (y+v) n := by
  right
  rw [parallel]
  exact (Nat.mul_le_mul_left reachRatio (outer_mono (Nat.le_succ _))).trans p.sep

theorem Spaced.flip (p : Spaced x y n) : Spaced y x n := by
  unfold Spaced;rw [Loop.reverse];exact p

omit [NeZero L] in
theorem choose_height (x y : Sites 2 L) :
    ∃ n, Spaced x y n ∧ sep x y < reachRatio*outer (n+1) := by
  have e : ∃ m : ℕ, sep x y < reachRatio*outer (m+1) := by
    refine ⟨L,(sep_bound x y).trans_lt ?_⟩
    have h : L < outer (L+1) :=
      (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have := (span_buffer (L+1)).2
    omega
  refine ⟨Nat.find e,?_,Nat.find_spec e⟩
  by_cases a : Nat.find e = 0
  · exact Or.inl a
  right
  have g := Nat.find_min e (show Nat.find e - 1 < Nat.find e by omega)
  rw [Nat.sub_add_cancel (by omega)] at g
  exact le_of_not_gt g

omit [NeZero L] in
theorem pair_in {e : Roads 2 L} :
    e ∈ pairBox x y r ↔ sep e.1 x ≤ r ∨ sep e.1 y ≤ r := by simp [pairBox,box]

omit [NeZero L] in
theorem pair_up (x y : Sites 2 L) (q : r ≤ R) : pairBox x y r ⊆ pairBox x y R :=
  union_subset_union (box_up _ q) (box_up _ q)

theorem pair_shift (x y : Sites 2 L) (q : sep v 0 + r ≤ R) :
    pairBox (x+v) (y+v) r ⊆ pairBox x y R := by
  have u (z w : Sites 2 L) (a : sep w (z+v) ≤ r) : sep w z ≤ R := by
    have t := Loop.triangle w (z+v) z;rw [offset] at t;omega
  intro e i
  exact pair_in.mpr ((pair_in.mp i).imp (u _ _) (u _ _))

def innerSites (n : ℕ) (x y : Sites 2 L) : Finset (Sites 2 L) :=
  if n=0 then ∅ else Loop.cube x (3*outer n) ∪ Loop.cube y (3*outer n)

def band (n : ℕ) (x y : Sites 2 L) := (innerSites n x y).toList

omit [NeZero L] in
theorem band_nodup (n : ℕ) (x y : Sites 2 L) : (band n x y).Nodup := nodup_toList _

omit [NeZero L] in
theorem in_band : z ∈ band (n+1) x y ↔ sep z x ≤ 3*outer (n+1) ∨ sep z y ≤ 3*outer (n+1) := by
  simp [band,innerSites,Loop.in_cube]

omit [NeZero L] in
theorem in_band_le (h : z ∈ band n x y) : sep z x ≤ 3*outer n ∨ sep z y ≤ 3*outer n := by
  cases n with
  | zero => simp [band,innerSites] at h
  | succ n => exact in_band.mp h

end Drum
end HH
