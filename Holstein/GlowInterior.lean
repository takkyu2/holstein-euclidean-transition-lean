module

public import Holstein.GlowControl
public import Holstein.GlowAdjoint

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Glow

open Period Z8
variable {d L R r : ℕ} [NeZero L] {x y z : Sites d L} {i j : Fin d}

def localSum (F : Sites d L → ℝ) (y : Sites d L) (r : ℕ) := ∑ x, F x * mask r x y

theorem decay (a : 1 ≤ d) (b : d ≤ 3) (h : 4*(4*r+1)<L) (j : 1 ≤ r)
    {F : Sites d L → ℝ} (p : ∀ x, 0 ≤ F x)
    (s : ∀ x, sep x y < 4*r → 0 ≤ lap F x) :
    localSum F y r ≤ (5/6) * localSum F y (4*r) := by
  have z : 0 ≤ ∑ x, F x * lap (hill (4*r) y) x := by
    rw [adjoint]
    refine sum_nonneg (fun x _ => ?_)
    rcases lt_or_ge (sep x y) (4*r) with l|l
    · exact mul_nonneg (hill_nonneg ..) (s x l)
    simp [edge_zero l]
  let C := (d:ℝ)*32*r^2
  have g : 0 < C := by
    have : 0 < d := a
    have : 0 < r := j
    unfold C;positivity
  have u : 0 ≤ C*(5*localSum F y (4*r) - 6*localSum F y r) := by
    refine z.trans ?_
    simp only [localSum,mul_sub,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun i _ => test b h j x y i))
      (p x)).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold C;ring
  linarith only [nonneg_of_mul_nonneg_right u g]

end Glow
end HH
