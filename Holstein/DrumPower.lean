module

public import Holstein.DrumRoll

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
open Wave
variable {Q : Glow.Field 2 L → ℝ} {H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ}

variable {ω : Fin 2 → ℤ} {d m₀ : ℝ}

def depth (r : ℕ) := ((r:ℝ)+1)^(-(1/1024:ℝ))

theorem depth_pos (r : ℕ) : 0 < depth r := by unfold depth;positivity

theorem depth_mono (h : r ≤ R) : depth R ≤ depth r := by
  rw [depth,depth,Real.rpow_neg (by positivity),Real.rpow_neg (by positivity)]
  exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast Nat.add_le_add_right h 1) (by norm_num))

theorem depth_small (r : ℕ) : depth r ≤ 1 := by
  simpa [depth] using depth_mono (Nat.zero_le r)

theorem depth_big (r : ℕ) : 1/((r:ℝ)+1) ≤ depth r := by
  rw [depth,Real.rpow_neg (by positivity),one_div]
  exact inv_anti₀ (by positivity) (le_trans (Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ r+1 by simp) (show (1/1024:ℝ) ≤ 1 by norm_num)) (Real.rpow_one _).le)

omit [NeZero L] in
theorem Spaced.depth (a : Spaced x y n) : Drum.depth (Z8.sep x y) ≤ slack n := by
  rcases a with rfl|g
  · simpa [slack,unit] using depth_small (Z8.sep x y)
  have h : outer n ≤ Z8.sep x y := (Nat.le_mul_of_pos_left _ (by unfold reachRatio;positivity : 0 < reachRatio)).trans g
  have e : (outer n:ℝ)^(1/1024:ℝ) = unit n := by
    rw [outer,Nat.cast_pow,Nat.cast_ofNat,Nat.mul_comm,pow_mul,
      ← Real.rpow_natCast_mul (by positivity)]
    norm_num [unit]
  rw [Drum.depth,Real.rpow_neg (by positivity),slack,one_div (unit n),← e]
  have i : 0 < (outer n:ℝ) := by exact_mod_cast outer_one n
  have u : (outer n:ℝ) ≤ (Z8.sep x y:ℝ)+1 := (Nat.cast_le.mpr h).trans (by linarith)
  exact inv_anti₀ (by positivity) (Real.rpow_le_rpow i.le u (by norm_num))

theorem Scene.power (s : Scene p S k Q U) (q : Family S H) (x y : Sites 2 L) :
    ∑ z, wall U H 0 (x+z) (y+z) ≤
      ∑ _z : Sites 2 L, ENNReal.ofReal (1-depth (Z8.sep x y)/4)*vault U := by
  obtain ⟨n,a,t⟩ := choose_height x y
  exact (s.square q a t).trans (sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (by linarith only [a.depth])) bot_le)

end Drum
end HH
