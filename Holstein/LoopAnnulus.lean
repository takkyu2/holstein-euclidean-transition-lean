module

public import Holstein.LoopTrim

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {u v : Chain d L ℤ} {p : Sites d L → ℤ} {q : Tile d L ℤ}
variable {F : Glow.Field d L} {B : ℝ}

omit [NeZero L] in
theorem remove_mass (q : Tile d L ℤ) (A : Finset (Sites d L)) :
    bulk (q-trim q A) + bulk (trim q A) = bulk q := by
  simp only [bulk_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : x ∈ A <;> simp [loadAt,trim,e]

omit [NeZero L] in
theorem gap (q : Tile d L ℤ) (z : Sites d L) :
    ∃ k ≤ bulk q, ∀ y ∈ marks q, sep y z < 3*k+1 ∨ 3*k+2 < sep y z := by
  let T := (marks q).image fun y => sep y z/3
  have j : T.card ≤ bulk q := card_image_le.trans (marks_card _)
  have w : ¬ range (bulk q+1) ⊆ T := fun h =>
    Nat.not_succ_le_self _ ((card_range _).symm.le.trans ((card_le_card h).trans j))
  obtain ⟨i,e,h⟩ := not_subset.mp w
  refine ⟨i,Nat.le_of_lt_succ (mem_range.mp e),fun y u => ?_⟩
  have s : sep y z/3 ≠ i := fun a => h (mem_image.mpr ⟨y,u,a⟩)
  omega

theorem slope (p : 3 ≤ L) (z : Sites d L) {k : ℕ}
    (t : ∀ y ∈ marks q, sep y z < 3*k+1 ∨ 3*k+2 < sep y z)
    (x : Sites d L) (i j a : Fin d) :
    D a (trim q (cube z (3*k)) i j) x =
      if sep x z ≤ 3*k+1 then D a (q i j) x else 0 := by
  have e (y : Sites d L) (l : sep y z ≤ sep x z + 1) (r : sep x z ≤ sep y z+1) :
      trim q (cube z (3*k)) i j y = if sep x z ≤ 3*k+1 then q i j y else 0 := by
    by_cases u : y ∈ marks q
    · have := t y u
      simp only [trim,in_cube];split_ifs <;> first | rfl | omega
    simp [trim,zero_off u]
  rw [D,e x (by omega) (by omega),e (x+Period.shift a) (sep_step p x z a).1 (sep_step p x z a).2]
  split <;> simp [D]

end Loop
end HH
