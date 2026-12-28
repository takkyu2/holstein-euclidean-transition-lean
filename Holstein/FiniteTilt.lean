module

public import Holstein.TiltPressure

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Flow Heat Macro

variable {d m L : ℕ} [NeZero m] [NeZero L] {β t h c : ℝ}

def excessAt (d m : ℕ) [NeZero m] (c t h : ℝ) (n : ℕ) :=
  rho d m t (beta c m t) (field m t h) n

theorem terminal_slope (d m : ℕ) [NeZero m] (t : ℝ) (b : 1 ≤ β)
    (n : ℕ) (x y : ℝ) :
    press d m t β y n - press d m t β x n ≤ (y-x) * rho d m t β y n := by
  have a := (strict_press d m b t n).convexOn
  have py := free_deriv (budget d m (show 3 ≤ n+3 by omega)) b t y
  rcases lt_trichotomy x y with p|p|p
  · have l := a.slope_le_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) p py
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr p),mul_comm] at l
    exact l
  · simp [p]
  · have l := a.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) p py
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr p)] at l
    unfold press rho
    linarith only [l]

theorem tangent (d m : ℕ) [NeZero m] (ht : 0 < t) (b : 1 ≤ beta c m t)
    (n : ℕ) (k l q : ℝ) (hq : 0 < q) :
    let u := tunedField (Fin m) c k q l
    perCell d m c t u n - perCell d m c t k n ≤
      2*l/q * excessAt d m c t u n := by
  let u := tunedField (Fin m) c k q l
  have p := zero_lt_one.trans_le b
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have g := scale_pos m ht
  have hp : 0 < c := (div_pos_iff_of_pos_right g).mp p
  have v : 2*m*beta c m t*(field m t u - field m t k) = 2*l/q := by
    unfold beta field u tunedField
    rw [show size (Fin m) = m by simp [size]]
    field_simp
    ring
  dsimp only [perCell,excessAt]
  rw [← mul_sub,← v,mul_assoc (2*m*beta c m t)]
  exact mul_le_mul_of_nonneg_left
    (terminal_slope d m t b n (field m t k) (field m t u))
    (mul_pos (by positivity : 0 < 2*(m:ℝ)) p).le

theorem monotone_read (d m : ℕ) [NeZero m] (ht : 0 < t) (b : 1 ≤ beta c m t)
    (n : ℕ) : StrictMono (fun h => excessAt d m c t h n) :=
  (density_strict (budget d m (show 3 ≤ n+3 by omega)) b t).comp
    (fun _ _ h => mul_lt_mul_of_pos_left h (scale_pos m ht))

end Z8
end HH
