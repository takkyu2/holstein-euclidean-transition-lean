module

public import Holstein.StarChoice

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Fold

open Word Matrix

open Gas

variable {V : Type} [DecidableEq V] {C S : Finset V} {r B : ℝ}

omit [DecidableEq V] in
theorem count_mob (f : Finset V → ℂ) {M : ℝ} (h : ∀ A ⊆ C, ‖f A‖ ≤ M) :
    ‖mob f C‖ ≤ 2^C.card * M := by
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => M) ?_).trans_eq ?_)
  · intro a u
    simpa using h a (mem_powerset.mp u)
  · rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]

theorem subweight (f : Finset V → ℂ) (p : S ⊆ C) (g : C.card ≤ 196*S.card)
    (l : 0 ≤ r) (u : r ≤ 1) (b : 1 ≤ B)
    (h : ∀ A ⊆ C \ S, ‖mob (fun T => f (A ∪ T)) S‖ ≤
      B^C.card * ((r/(2*B))^196)^S.card) :
    ‖mob f C‖ ≤ r^C.card := by
  have j : 0 < B := zero_lt_one.trans_le b
  have k : r / (2*B) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have s := count_mob (fun A => mob (fun T => f (A ∪ T)) S) h
  rw [← mob_union f sdiff_disjoint,sdiff_union_of_subset p,← pow_mul] at s
  refine s.trans ((mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (card_le_card (sdiff_subset (s:=C) (t:=S))))
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) k g)
        (by positivity)) (by positivity) (by positivity)).trans_eq ?_)
  rw [← mul_assoc,← mul_pow,← mul_pow,mul_div_cancel₀ _ (by positivity)]

end Fold
end HH
