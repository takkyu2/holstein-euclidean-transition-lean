module

public import Holstein.GlowInterior

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Glow

open Period Z8
variable {d L R r : ℕ} [NeZero L] {x y z : Sites d L} {i j : Fin d}

def zoom : ℕ := 4^16

theorem repeat_bound (a : 1 ≤ d) (b : d ≤ 3) (n : ℕ) (h : 4*(4^n*r+1)<L) (j : 1 ≤ r)
    {F : Sites d L → ℝ} (p : ∀ x, 0 ≤ F x)
    (s : ∀ x, sep x y < 4^n*r → 0 ≤ lap F x) :
    localSum F y r ≤ (5/6)^n * localSum F y (4^n*r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc] at h s
    have k : 1 ≤ 4^n*r := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have i := decay a b h k p s
    have l := ih (by omega) (fun x u => s x (by omega))
    rw [pow_succ,pow_succ' 4,mul_assoc,mul_assoc]
    exact l.trans (mul_le_mul_of_nonneg_left i (by positivity))

theorem small (a : 1 ≤ d) (b : d ≤ 3) (h : 4*(zoom*r+1)<L) (j : 1 ≤ r)
    {F : Sites d L → ℝ} (s : ∀ x, sep x y < zoom*r → lap F x = 0) :
    localSum (fun x => F x^2) y r ≤ (1/16) * ∑ x, F x^2 := by
  have t := repeat_bound a b 16 h j (fun x => sq_nonneg (F x))
    (fun x u => subharmonic F (s x u))
  have z (x : Sites d L) : mask (4^16*r) x y ≤ 1 := by unfold mask;split <;> norm_num
  refine t.trans (le_trans (mul_le_mul_of_nonneg_left (c:=∑ x, F x^2) ?_ (by positivity : 0 ≤ ((5:ℝ)/6)^16)) ?_)
  · exact sum_le_sum fun x _ => mul_le_of_le_one_right (sq_nonneg _) (z _)
  exact mul_le_mul_of_nonneg_right (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)

end Glow
end HH
