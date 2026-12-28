module

public import Holstein.LocalTest

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Fold

open Word Matrix

open Gas
variable {V : Type} [DecidableEq V] {C S : Finset V} {r B : ℝ}

def toll (B r : ℝ) (j : ℕ) := (2*B/r)^j

theorem except (f : Finset V → ℂ) (p : S ⊆ C) {j : ℕ} (g : C.card ≤ 196*S.card + j)
    (l : 0 < r) (u : r ≤ 1) (b : 1 ≤ B)
    (h : ∀ A ⊆ C \ S, ‖mob (fun T => f (A ∪ T)) S‖ ≤
      B^C.card * ((r/(2*B))^196)^S.card) :
    ‖mob f C‖ ≤ toll B r j * r^C.card := by
  have a : 0 < B := zero_lt_one.trans_le b
  have k : r / (2*B) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have s := count_mob (fun A => mob (fun T => f (A ∪ T)) S) h
  rw [← mob_union f sdiff_disjoint,sdiff_union_of_subset p,← pow_mul] at s
  have t : (r / (2 * B)) ^ (196*S.card) ≤ toll B r j * (r / (2*B)) ^ C.card := by
    have q := pow_le_pow_of_le_one (by positivity) k g
    rw [pow_add] at q
    refine le_trans (b:=toll B r j * ((r/(2*B))^(196*S.card) * (r/(2*B))^j)) ?_
      (mul_le_mul_of_nonneg_left q (by unfold toll;positivity))
    rw [mul_left_comm,toll,← mul_pow,div_mul_div_cancel₀ l.ne',div_self (by positivity),
      one_pow,mul_one]
  refine s.trans ((mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (card_le_card (sdiff_subset (s:=C) (t:=S))))
      (mul_le_mul_of_nonneg_left t (by positivity)) (by positivity) (by positivity)).trans_eq ?_)
  rw [← mul_assoc,← mul_pow,mul_left_comm,← mul_pow,mul_div_cancel₀ _ (by positivity)]

end Fold
end HH
