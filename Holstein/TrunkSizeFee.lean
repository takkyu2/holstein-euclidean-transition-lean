module

public import Holstein.TrunkCover

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r s D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable [NeZero L] {i j : Fin d} {F : Glow.Field d L} {q : Loop.Tile d L ℤ}
variable {k : ℝ} {p : List (Finset (Sites d L))} {u : Loop.Chain d L ℤ}
    {G : Glow.Field d L}

theorem unit_ge (p : m ≤ n) : unit m ≤ unit n :=
  pow_le_pow_right₀ (by norm_num) p

theorem fee_mono (h : d ≤ 3) (g : (m:ℝ) ≤ unit n) :
    Loop.fee d (3*m) m ≤ unit (8*n+32) := by
  have z := unit_one n
  have e : (d:ℝ) ≤ 4 := by exact_mod_cast h.trans (by decide : 3 ≤ 4)
  have t : (2*((3*m:ℕ):ℝ)+2)^d ≤ (8*unit n)^3 := by
    apply le_trans _ (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 8*unit n) h)
    apply pow_le_pow_left₀ (by positivity)
    push_cast;linarith only [g,z]
  have u : 2*((3*m:ℕ):ℝ)+1 ≤ 8*unit n := by push_cast;linarith only [g,z]
  have y := (pow_le_pow_left₀ (by positivity) (show 2*((3*m:ℕ):ℝ)+1 ≤ 2*((3*m:ℕ):ℝ)+2 by
    linarith) d).trans t
  have b : 0 < unit n := unit_pos _
  have a : √((2*((3*m:ℕ):ℝ)+1)^d*d) ≤ (8*unit n)^3*4 := by
    apply Real.sqrt_le_iff.mpr
    have v : 1 ≤ (8*unit n)^3*4 := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith)) (by norm_num)
    exact ⟨by positivity,(mul_le_mul y e (by positivity) (by positivity)).trans (by nlinarith)⟩
  calc
    _ ≤ (8*unit n)^3*4 * ((8*unit n)^3*(8*unit n*unit n)*8) := by
      unfold Loop.fee
      have y' : 2*π ≤ 8 := by linarith only [Real.pi_le_four]
      gcongr
    _ = unit (8*n+26) := by
      simp only [unit,pow_add,mul_comm 8 n,pow_mul];ring
    _ ≤ _ := unit_ge (by omega)

end Trunk
end HH
