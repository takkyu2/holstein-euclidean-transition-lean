module

public import Holstein.RailCount

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Rail

open scoped ENNReal
open Period Z8 Wave Glow Grove Trunk
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L} {i j : Fin d}
    {a r k s t : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}

abbrev Block (A : Finset (Sites d L)) :=
  {q : Loop.Tile d L ℤ // Loop.marks q ⊆ A}

def digits (q : Block A) : (A × Fin d × Fin d) → ℤ :=
  fun p => q.val p.2.1 p.2.2 p.1

omit [NeZero L] in
theorem digits_inj (A : Finset (Sites d L)) : Function.Injective (digits (A:=A)) := by
  intro q r t
  apply Subtype.ext
  funext i j x
  by_cases a : x ∈ A
  · exact congrFun t (⟨x,a⟩,i,j)
  exact (Loop.zero_off (mt (@q.property x) a) i j).trans
    (Loop.zero_off (mt (@r.property x) a) i j).symm

omit [NeZero L] in
theorem digits_size (q : Block A) : size (digits q) = Loop.bulk q.val := by
  simp only [size,digits,Fintype.sum_prod_type]
  change ∑ x : A, Loop.loadAt q.val x = _
  have e := Loop.bulk_sum (Loop.trim q.val A)
  simp only [Loop.trim_at,← sum_filter,filter_mem_eq_inter,univ_inter] at e
  rw [total_trim q.property] at e
  exact (sum_attach A (Loop.loadAt q.val)).trans e.symm

omit [NeZero L] in
theorem block_sum (j : d ≤ 3) (A : Finset (Sites d L)) :
    (∑' q : Block A, pos (-(Loop.bulk q.val:ℝ))) ≤ pos (18*A.card) := by
  simp_rw [← digits_size]
  refine (tsum_comp_le_tsum_of_injective (digits_inj A)
    (fun v => pos (-(size v:ℝ)))).trans ((sum_size _).trans ((pos_nat _).trans ?_))
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
  apply pos_mono
  push_cast
  have e : (d:ℝ) ≤ 3 := by exact_mod_cast j
  have f : (d:ℝ)*d ≤ 9 := by nlinarith [Nat.cast_nonneg (α:=ℝ) d]
  linarith only [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) A.card)]

end Rail
end HH
