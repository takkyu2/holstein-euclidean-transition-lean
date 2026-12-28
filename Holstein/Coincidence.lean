module

public import Holstein.Collisions

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Mark

variable {I : Type} {m : ℕ}

theorem match_two (x y : I → Fin m) (a : Function.Injective x) (b : Function.Injective y) :
    ∃ ρ : Equiv.Perm (Fin m), ∀ i, ρ (x i) = y i := by
  classical
  let z := (Equiv.ofInjective x a).symm.trans (Equiv.ofInjective y b)
  refine ⟨z.extendSubtype,fun i => ?_⟩
  rw [z.extendSubtype_apply_of_mem (x i) ⟨i,rfl⟩]
  change (z ((Equiv.ofInjective x a) i)).val = _
  simp [z]

def Symmetric (f : (I → Fin m) → ℂ) : Prop :=
  ∀ (ρ : Equiv.Perm (Fin m)) x, f (ρ ∘ x) = f x

theorem common {f : (I → Fin m) → ℂ} (a : Symmetric f) (x y : I → Fin m)
    (i : Function.Injective x) (j : Function.Injective y) : f x = f y := by
  obtain ⟨ρ,s⟩ := match_two x y i j
  exact (a ρ x).symm.trans (congrArg f (funext s))

variable [Fintype I] [Nonempty I]

theorem square_expect (f : I → ℂ) :
    ‖univ.expect f‖^2 ≤ univ.expect (fun i => ‖f i‖^2) := by
  have a := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => ‖f i‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at a
  have b := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ f) 2).trans a
  have p : 0 < (Fintype.card I:ℝ) := by positivity
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,norm_div,
    Complex.norm_natCast,div_pow]
  field_simp
  exact b

theorem norm_expect (f : I → ℂ) :
    ‖univ.expect f‖ ≤ univ.expect (fun i => ‖f i‖) := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le univ f) (by positivity)

variable [DecidableEq I] {C : ℝ} {f : (I → Fin m) → ℂ}

omit [Nonempty I] in
theorem point_bound (a : Symmetric f) (b : ∀ x, ‖f x‖ ≤ C) (x y : I → Fin m) :
    ‖f x - f y‖ ≤ (2*C)*(bill x + bill y) ∧
      ‖f x - f y‖^2 ≤ (2*C)^2*(bill x + bill y) := by
  have c := (norm_nonneg _).trans (b x)
  have g : ‖f x - f y‖ ≤ 2*C :=
    (norm_sub_le ..).trans (by linarith only [b x,b y])
  have d := add_nonneg (bill_nonneg x) (bill_nonneg y)
  by_cases u : 1 ≤ bill x + bill y
  · exact ⟨g.trans (le_mul_of_one_le_right (by positivity) u),
      (pow_le_pow_left₀ (norm_nonneg _) g _).trans (le_mul_of_one_le_right (sq_nonneg _) u)⟩
  have i : Function.Injective x :=
    Classical.byContradiction fun l => u ((bill_large x l).trans (le_add_of_nonneg_right (bill_nonneg y)))
  have j : Function.Injective y :=
    Classical.byContradiction fun l => u ((bill_large y l).trans (le_add_of_nonneg_left (bill_nonneg x)))
  rw [common a x y i j,sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ 0)]
  exact ⟨mul_nonneg (by positivity) d,mul_nonneg (sq_nonneg _) d⟩

end Mark
end HH
