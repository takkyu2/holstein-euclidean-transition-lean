module

public import Holstein.Specification

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Mark

/-! Shared labels for the two electron hops on one intercell bond. -/

variable {m : ℕ}

def same (f : Fin m → Fin m → ℂ) : ℂ := (∑ i, f i i) / (m:ℂ)

def different (f : Fin m → Fin m → ℂ) : ℂ :=
  (∑ i, ∑ j ∈ univ.erase i, f i j) / ((m:ℂ)*((m:ℂ)-1))

def amplitude (m : ℕ) : ℂ := (√((m:ℝ)-1) : ℝ)

theorem normalized_same (hm : 0 < m) : same (fun _ _ : Fin m => 1) = 1 := by
  simp only [same,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact div_self (by exact_mod_cast hm.ne')

theorem normalized_different (hm : 1 < m) : different (fun _ _ : Fin m => 1) = 1 := by
  have p : (m:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm.ne')
  simp only [different,sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Nat.cast_sub hm.le,Nat.cast_one]
  exact div_self (mul_ne_zero (by exact_mod_cast (Nat.zero_lt_of_lt hm).ne') p)

theorem double (hm : 0 < m) : amplitude m * amplitude m = (m:ℂ) - 1 := by
  have p : (0:ℝ) ≤ (m:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hm)
  rw [amplitude,← Complex.ofReal_mul,Real.mul_self_sqrt p]
  push_cast
  rfl

theorem signed_identity (hm : 1 < m) (c : ℂ) (w f g : Fin m → Fin m → ℂ) :
    c * (same (fun i j => w i j * f i j * g i j) +
      different (fun i j => w i j * (amplitude m * f i j) * (amplitude m * g i j))) =
      c / (m:ℂ) * ∑ i, ∑ j, w i j * f i j * g i j := by
  have p : (m:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm.ne')
  have z : (m:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hm).ne'
  have a (i j : Fin m) : w i j * (amplitude m * f i j) * (amplitude m * g i j) =
      ((m:ℂ)-1) * (w i j * f i j * g i j) := by rw [← double (by omega : 0 < m)]; ring
  have b (i : Fin m) : ∑ j, w i j * f i j * g i j =
      w i i * f i i * g i i + ∑ j ∈ univ.erase i, w i j * f i j * g i j :=
    (add_sum_erase _ (fun j => w i j * f i j * g i j) (mem_univ i)).symm
  simp only [different,same,a,← Finset.mul_sum,b,sum_add_distrib]
  field_simp

theorem off_vanish (f : Fin m → Fin m → ℂ) (h : ∀ i j, i ≠ j → f i j = 0) :
    different f = 0 := by
  have p (i : Fin m) : ∑ j ∈ univ.erase i, f i j = 0 :=
    sum_eq_zero fun j hj => h i j (ne_of_mem_erase hj).symm
  simp only [different,p,sum_const_zero,zero_div]

end Mark
end HH
