module

public import Holstein.Highest

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


def coin (r : ℝ) (b : Bool) := (1 - r * sign b) / 2
theorem coin_sum (r : ℝ) : ∑ b, coin r b = 1 := by
  simp [coin,sign]; ring

theorem coin_nn {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1) (k) : 0 ≤ coin r k := by
  cases k <;> simp [coin,sign] <;> linarith

theorem coin_entropy (r : ℝ) :
    ∑ b, coin r b * log (coin r b) = -Cell.entropy r := by
  rw [Fintype.sum_bool,Cell.entropy,binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog_eq_neg,show coin r true = (1+r)/2 by simp [coin,sign],
    show coin r false = 1-(1+r)/2 by simp [coin,sign]; ring]
  ring

variable {X : Type} [Fintype X]

def toss (r : ℝ) (i : GroupState X) := ∏ x, coin r (i x)

theorem toss_sum (X : Type) [Fintype X] [DecidableEq X] (r : ℝ) :
    ∑ i : GroupState X, toss r i = 1 := by
  unfold toss
  rw [← Fintype.prod_sum (κ:=fun _ : X => Bool) (fun _ b => coin r b)]
  simp only [coin_sum,prod_const_one]

theorem z_formula (i : GroupState X) (f : Bool → ℝ) :
    ∑ x, f (i x) = size X * ((f true + f false) / 2) +
      totalZ i * ((f true - f false) / 2) := by
  have g (b) : f b = (f true + f false) / 2 + -sign b * ((f true - f false) / 2) := by
    cases b <;> simp [sign] <;> ring
  rw [totalZ,Finset.sum_mul,show size X * ((f true + f false) / 2) =
    ∑ _ : X, (f true + f false) / 2 by simp [size],← sum_add_distrib]
  exact sum_congr rfl fun _ _ => g _

theorem toss_exact (i : GroupState X) (r : ℝ)
    (a : 0 ≤ r) (b : r ≤ 1) (e : totalZ i = size X * r) :
    toss r i = exp (-size X * Cell.entropy r) := by
  have g (x) : 0 < coin r (i x) := by
    cases h : i x
    · have k : 0 < ∑ y, (1 - -sign (i y)) := by
        apply sum_pos' _ ⟨x,mem_univ _,by norm_num [h,sign]⟩
        intro y _
        cases i y <;> norm_num [sign]
      rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← size,← totalZ,e] at k
      simp only [coin,sign,Bool.false_eq_true,↓reduceIte,mul_one]
      have f : r ≠ 1 := by rintro rfl; linarith
      linarith [b.lt_of_ne f]
    · simp [coin,sign];linarith
  have t : ∑ x, log (coin r (i x)) = -size X * Cell.entropy r := by
    rw [z_formula i (fun b => log (coin r b)),e,neg_mul,← mul_neg,← coin_entropy,
      Fintype.sum_bool]
    have f (b) : coin r b = (1 - r * sign b) / 2 := rfl
    simp only [f,sign,Bool.false_eq_true,↓reduceIte]; ring
  rw [← t,exp_sum]
  exact prod_congr rfl (fun x _ => (exp_log (g x)).symm)

variable [DecidableEq X] [Nonempty X]

def chargeCost (i : GroupState X) := size X * Cell.entropy (topZ i / size X)

theorem multiplicity (i : GroupState X) :
    (blockSize i : ℝ) * exp (-chargeCost i) ≤ 1 := by
  obtain ⟨j,_,e,k,_,n⟩ := top_certificate i
  let r := topZ i / size X
  have a : 0 ≤ r := div_nonneg n (size_pos _).le
  have b : r ≤ 1 := (div_le_one (size_pos X)).mpr (top_bound _)
  let B := blockAt X (eig j) (totalZ j)
  have v (l) (hl : l ∈ B) : exp (-chargeCost i) = toss r l := by
    rw [toss_exact _ _ a b,chargeCost,neg_mul]
    unfold r
    rw [(mem_block.mp hl).2,e,mul_div_cancel₀ _ (size_pos _).ne']
  calc
    _ ≤ (blockSize j : ℝ) * exp (-chargeCost i) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast k) (exp_pos _).le
    _ = ∑ _l ∈ B, exp (-chargeCost i) := by rw [sum_const,nsmul_eq_mul];rfl
    _ = ∑ l ∈ B, toss r l := sum_congr rfl v
    _ ≤ ∑ l, toss r l := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => prod_nonneg fun _ _ => coin_nn a b _)
    _ = 1 := toss_sum X _

end Macro
end HH
