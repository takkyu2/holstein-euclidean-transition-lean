module

public import Holstein.PolarFrequency

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Period
variable {d L k : ℕ} [NeZero L]

omit [NeZero L] in
theorem cosine_frequency (hk : 0 < k) (hl : k < L) : cos (frequency L k) ≠ 1 := by
  have h : 0 < (L:ℝ) := Nat.cast_pos.mpr (hk.trans hl)
  have l : 0 < frequency L k := by unfold frequency; positivity
  have r : frequency L k < 2*π := by
    rw [frequency,div_lt_iff₀ h,mul_comm (2*π)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hl) (by positivity)
  intro q
  obtain ⟨n,e⟩ := (cos_eq_one_iff _).mp q
  rw [← e] at l r
  have n₁ : 0 < (n:ℝ) := pos_of_mul_pos_left l (by positivity)
  have n₂ : (1:ℤ) ≤ n := by
    have : (0:ℤ) < n := by exact_mod_cast n₁
    omega
  exact r.not_ge (le_mul_of_one_le_left (by positivity) (by exact_mod_cast n₂))

theorem cosine_sum (hk : 0 < k) (hl : k < L) (b : Fin d) :
    (∑ x, cosine L k b x) = 0 := by
  let p := frequency L k
  let s (r : ℝ) := ∑ x : Sites d L, cos (p * (x b).val + r)
  have step (r : ℝ) : s (p+r) = s r := by
    refine Fintype.sum_equiv (Equiv.addRight (Period.shift b : Sites d L)) _ _ (fun x => ?_)
    simp only [Equiv.coe_addRight,Pi.add_apply,Period.shift,delta,ite_true,Pi.single_eq_same]
    rw [cosine_shift,Fin.val_one',Nat.mod_eq_of_lt (show 1 < L by omega),Nat.cast_one,mul_one,add_assoc]
  have z : s p + s (-p) = s 0 * (2*cos p) := by
    unfold s
    rw [← Finset.sum_add_distrib,Finset.sum_mul]
    refine sum_congr rfl fun x _ => ?_
    simp only [cos_add,cos_neg,sin_neg,add_zero]
    ring
  have j : s p = s 0 := by simpa only [add_zero] using step 0
  have w : s 0 = s (-p) := by simpa only [add_neg_cancel] using step (-p)
  rw [j,← w] at z
  have h : s 0 * (cos p-1) = 0 := by linarith only [z]
  have u := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (cosine_frequency hk hl))
  simpa [cosine,s,p] using u

theorem cosine_square (hk : 0 < k) (hl : 2*k < L) (b : Fin d) :
    (∑ x, cosine L k b x ^ 2) = (L:ℝ)^d/2 := by
  have p (x : Sites d L) : cosine L (2*k) b x = 2 * (cosine L k b x)^2 - 1 := by
    rw [cosine,cosine,← cos_two_mul]
    unfold frequency
    push_cast
    congr 1
    ring
  have h := cosine_sum (by omega : 0 < 2*k) hl b
  simp only [p,Finset.sum_sub_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,
    card_univ,Sites,Box,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_one] at h
  linarith only [h]

end Z8
end HH
