module

public import Holstein.RailWind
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

theorem wind_lower (j : 2 ≤ d) (L : ℕ) [NeZero L] (w : Fin d → ℤ) :
    16*(size w:ℝ) ≤ ‖wind L w‖^2 := by
  rw [field_norm,size,Nat.cast_sum,mul_sum]
  have m : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  refine sum_le_sum fun i _ => (Loop.instant _).trans ?_
  simp only [wind_val,sum_const,nsmul_eq_mul,card_univ,
    show Fintype.card (Sites d L) = L^d by simp [Sites,Z8.Box],Nat.cast_pow]
  have e : (L:ℝ)^2 ≤ (L:ℝ)^d := pow_le_pow_right₀ m j
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e (sq_nonneg _))
  exact le_of_eq (by rw [← mul_pow,mul_div_cancel₀ _ (by linarith : (L:ℝ) ≠ 0)])

theorem size_ne (h : w ≠ 0) : 1 ≤ size w := by
  by_contra! a
  apply h
  funext i
  have t : (w i).natAbs ≤ size w :=
    single_le_sum (f:=fun j => (w j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact Int.natAbs_eq_zero.mp (by omega)

theorem wind_gap (j : 2 ≤ d) (L : ℕ) [NeZero L] (h : w ≠ 0) :
    16 ≤ ‖wind L w‖^2 := by
  have a : (1:ℝ) ≤ size w := by exact_mod_cast size_ne h
  linarith only [wind_lower j L w,a]

end Rail
end HH
