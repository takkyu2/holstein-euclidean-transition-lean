module

public import Holstein.LoopGlobal

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {f : Sites d L → ℤ} {q : Tile d L ℤ} {B : ℝ}

def costs (f : Sites d L → ℤ) (B : ℝ) := ∀ x, |(f x:ℝ)| ≤ B

theorem costs.sum (t : costs f B) (h : confined a r f) (i : Fin d) (x : Sites d L)
    (s : ℕ) (p : s ≤ L) :
    |((∑ n ∈ range s, f (atLine a i x n) : ℤ):ℝ)| ≤ r*B := by
  have b : 0 ≤ B := (abs_nonneg _).trans (t x)
  have y : (∑ n ∈ range s, f (atLine a i x n)) =
      ∑ n ∈ Ico (L-r) s, f (atLine a i x n) := by
    symm
    apply sum_subset (fun _ e => mem_range.mpr (mem_Ico.mp e).2)
    intro n u e
    have j := mem_range.mp u
    refine h _ (fun g => e (mem_Ico.mpr ⟨?_,j⟩))
    have l := g i
    rw [pos_line _ _ _ (j.trans_le p)] at l
    omega
  rw [y,Int.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun _ _ => t _)).trans ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) b

theorem costs.H (t : costs f B) (h : confined a r f) (i : Fin d) :
    costs (Loop.H a i f) (r*B) := by
  intro x;rw [Loop.H,Int.cast_neg,abs_neg]
  exact t.sum h i x _ (pos_small ..).le

theorem costs.P (t : costs f B) (h : confined a r f) (i : Fin d) :
    costs (Loop.P a i f) (r*B) := by
  intro x;rw [Loop.P]
  split
  · exact t.sum h i x _ le_rfl
  have b := (abs_nonneg _).trans (t x)
  rw [Int.cast_zero,abs_zero];positivity

end Loop
end HH
