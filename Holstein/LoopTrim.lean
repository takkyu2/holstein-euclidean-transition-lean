module

public import Holstein.LoopGauge

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {u v : Chain d L ℤ} {p : Sites d L → ℤ} {q : Tile d L ℤ}
variable {F : Glow.Field d L} {B : ℝ}

def loadAt (q : Tile d L ℤ) (x : Sites d L) :=
  ∑ i, ∑ j, (q i j x).natAbs

def marks (q : Tile d L ℤ) := univ.filter (fun x => 0 < loadAt q x)

omit [NeZero L] in
theorem bulk_sum (q : Tile d L ℤ) : bulk q = ∑ x, loadAt q x := by
  unfold loadAt bulk
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

omit [NeZero L] in
theorem zero_off (t : x ∉ marks q) (i j) : q i j x = 0 := by
  have w : (q i j x).natAbs ≤ loadAt q x := by
    refine (single_le_sum (f:=fun j => (q i j x).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans ?_
    exact single_le_sum (f:=fun i => ∑ j, (q i j x).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (w.trans (le_of_not_gt fun h =>
    t (mem_filter.mpr ⟨mem_univ _,h⟩))))

omit [NeZero L] in
theorem marks_card (q : Tile d L ℤ) : (marks q).card ≤ bulk q := by
  rw [bulk_sum]
  refine le_trans ?_ (sum_le_sum_of_subset (f:=loadAt q) (subset_univ (marks q)))
  simpa using sum_le_sum (s:=marks q) fun x t => show 1 ≤ loadAt q x from (mem_filter.mp t).2

def trim (q : Tile d L ℤ) (A : Finset (Sites d L)) : Tile d L ℤ :=
  fun i j x => if x ∈ A then q i j x else 0

omit [NeZero L] in
theorem trim_at (q : Tile d L ℤ) (A : Finset (Sites d L)) (x) :
    loadAt (trim q A) x = if x ∈ A then loadAt q x else 0 := by
  by_cases e : x ∈ A <;> simp [loadAt,trim,e]

end Loop
end HH
