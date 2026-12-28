module

public import Holstein.GlowBump

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Glow

open Period Z8
variable {d L R r : ℕ} [NeZero L] {x y z : Sites d L} {i j : Fin d}

def mask (R : ℕ) (x y : Sites d L) : ℝ := if sep x y ≤ R then 1 else 0

theorem test (v : d ≤ 3) (h : 4*(4*r+1)<L) (j : 1 ≤ r) (x y : Sites d L) (i : Fin d) :
    pair (hill (4*r) y) x i ≤
      160*r^2*mask (4*r) x y - 192*r^2*mask r x y := by
  by_cases k : sep x y ≤ 4*r
  · have u := bump (by omega : 4 ≤ L) (by omega : 4*(sep x y+1) < L) (4*r) i
    rw [Nat.cast_mul,Nat.cast_ofNat] at u
    have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1)
      (show (1:ℝ) ≤ r by exact_mod_cast j) 2
    rw [mask,mask,ite_eq_left k]
    by_cases a : sep x y ≤ r
    · rw [ite_eq_left a]
      have f := (radial_le x y).trans (mul_le_mul_of_nonneg_right
        (show (d:ℝ) ≤ 3 by exact_mod_cast v) (sq_nonneg _))
      have b := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) (Nat.cast_le.mpr a) 2
      linarith only [u,f,e,b,le_max_left ((4*(r:ℝ))^2-radial x y) 0]
    rw [ite_eq_right a]
    have b := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) (Nat.cast_le.mpr k) 2
    rw [Nat.cast_mul,Nat.cast_ofNat] at b
    linarith only [u,b,e,le_max_right ((4*(r:ℝ))^2-radial x y) 0]
  simp [beyond (by omega : 3 ≤ L) (not_le.mp k),mask,k,show ¬sep x y ≤ r by omega]

end Glow
end HH
