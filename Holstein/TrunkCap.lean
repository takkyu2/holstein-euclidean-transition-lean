module

public import Holstein.TrunkInvoice

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable [NeZero L] {i j : Fin d} {F : Glow.Field d L} {q : Loop.Tile d L ℤ}
variable {k : ℝ} {p : List (Finset (Sites d L))} {u : Loop.Chain d L ℤ}
    {G : Glow.Field d L}
variable {a c : Token d L} {l : List (Token d L)}

theorem block (d n : ℕ) (j : d ≤ 3) :
    (((2*outer n+1)^d*d : ℕ):ℝ) ≤ unit (3072*n+8) := by
  have c : 2*outer n+1 ≤ 2^(1024*n+2) := by
    have := outer_pos n
    rw [pow_add]
    change 2*outer n+1 ≤ outer n*4
    omega
  have h : (2*outer n+1)^d*d ≤ 2^(3072*n+8) := by
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left c d) (show d ≤ 2^2 by omega)).trans ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.add_le_add_right (Nat.mul_le_mul_left _ j) _).trans (by omega))
  unfold unit
  exact_mod_cast h

theorem cost_le {u : ℝ} (j : d ≤ 3) (m : u ≤ unit n) (p : 0 < n) :
    Grove.cost d u n ≤ unit (3100*n) := by
  have e := (add_le_add_left m (unit n)).trans_eq (unit_next n).symm
  have t := mul_le_mul e (block d n j) (by positivity) (unit_pos _).le
  rw [unit_mul] at t
  exact unit_plus t (le_refl (unit n)) (by omega) (by omega)

theorem price_le {u : ℝ} (j : d ≤ 3) (h : 0 ≤ u) (m : u ≤ unit n) (p : 0 < n) :
    8*Grove.cost d u n^2 ≤ unit (8192*n)*(1/2)^(n+1) := by
  have v : 0 ≤ Grove.cost d u n := by have := unit_pos n;unfold Grove.cost;positivity
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v (cost_le j m p) 2)
    (unit_pos 3).le
  rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rw [show (8:ℝ) = unit 3 by norm_num [unit]]
  change unit 3 * _ * unit (n+1) ≤ _
  refine (mul_le_mul_of_nonneg_right w (unit_pos _).le).trans ?_
  rw [sq,unit_mul,unit_mul,unit_mul]
  exact unit_ge (by omega)

end Trunk
end HH
