module

public import Holstein.SpreadDual

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Spread

open Period Z8 Loop
variable {L n : ℕ} [NeZero L] {z x y : Sites 2 L} {F : Glow.Field 2 L}
variable {q : Tile 2 L ℤ} {e : Sites 2 L → ℝ}

theorem distribute (b : 2*2^n < L) (q : Sites 2 L → ℝ) (z : Sites 2 L)
    (w : ∀ x, 2^n < sep x z → q x = 0) :
    Move z (4*2^n) q ((net q) • point z) ((∑ x, |q x|)*(8+4*(n:ℝ))) := by
  have e (x : Sites 2 L) : Move z (4*2^n) (q x • point x) (q x • point z)
      (|q x| * (8+4*(n:ℝ))) := by
    rcases le_or_gt (sep x z) (2^n) with p|p
    · exact (two b p (by simp [sep_self])).scale _
    rw [w x p,abs_zero,zero_smul,zero_smul,zero_mul]
    exact stationary ..
  have u := many (U:=fun x => q x • point x) (V:=fun x => q x • point z)
    (b:=fun x => |q x| * (8+4*(n:ℝ))) univ (fun i _ => e i)
  have h : (∑ x, q x • point x) = q := by funext y;simp [point,Finset.sum_apply]
  rw [h,← sum_smul,← sum_mul] at u
  exact u

def source (q : Tile 2 L ℤ) := fun x => Arc.step (q 0 1 x)

omit [NeZero L] in
theorem source_net (p : net (q 0 1) = 0) : net (source q) = 0 := by
  unfold net source Arc.step
  rw [← sum_mul,← Int.cast_sum,show (∑ x, q 0 1 x) = 0 from p];simp

omit [NeZero L] in
theorem source_size (q : Tile 2 L ℤ) :
    ∑ x, |source q x| ≤ (Loop.bulk q:ℝ)*(2*π) := by
  have h : (∑ x, (q 0 1 x).natAbs) ≤ Loop.bulk q := by
    refine (single_le_sum (f:=fun i => ∑ x, (q 0 i x).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ 1)).trans ?_
    exact single_le_sum (f:=fun i => ∑ j, ∑ x, (q i j x).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ 0)
  simp only [source,Arc.step,abs_mul,abs_of_pos (by positivity : 0 < 2*π),← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have e := Nat.cast_le (α:=ℝ) |>.mpr h
  have c (n : ℤ) : (n.natAbs:ℝ) = |(n:ℝ)| := by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  simp only [Nat.cast_sum,c] at e
  exact e

end Spread
end HH
