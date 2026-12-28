module

public import Holstein.FixedVisits

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace T5

open Matrix Heat Flow Word Macro Transport EndTrace Moment Phase

variable {m k : ℕ} {h c b R : ℝ}
variable {z : Tape k} {a : Color}

abbrev Draw (m : ℕ) := Fin m × Fin (m-1)
abbrev Draws (m k : ℕ) := (Fin k → Fin m) × (Fin k → Fin (m-1))
abbrev Kinds (k : ℕ) := Fin k → Bool

def other (i : Fin m) : Fin (m-1) ≃ ↥(univ.erase i) :=
  Fintype.equivOfCardEq (by simp)

def second (d : Bool) (p : Draw m) := if d then (other p.1 p.2).val else p.1
def boost (m : ℕ) (d : Bool) : ℂ := if d then Mark.amplitude m else 1

theorem other_ne (p : Draw m) : second true p ≠ p.1 :=
  ne_of_mem_erase (other p.1 p.2).property

theorem second_sum (i : Fin m) (f : Fin m → ℂ) :
    ∑ u, f (second true (i,u)) = ∑ j ∈ univ.erase i, f j := by
  have h := Equiv.sum_comp (other i) (fun j => f j.val)
  exact h.trans (sum_attach _ _)

theorem draw_same (hm : 1 < m) (f : Fin m → Fin m → ℂ) :
    univ.expect (fun p : Draw m => f p.1 (second false p)) = Mark.same f := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type]
  simp only [second,Bool.false_eq_true,↓reduceIte,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,Fintype.card_prod,Nat.cast_mul,Mark.same]
  have b : ((m-1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show m-1 ≠ 0 by omega)
  rw [mul_comm (m:ℂ),mul_div_mul_left _ _ b]

theorem draw_diff (hm : 1 < m) (f : Fin m → Fin m → ℂ) :
    univ.expect (fun p : Draw m => f p.1 (second true p)) = Mark.different f := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type]
  simp only [second_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_sub hm.le,
    Nat.cast_one,Mark.different]

theorem draw_identity (hm : 1 < m) (c : ℂ) (w f g : Fin m → Fin m → ℂ) :
    c * (∑ d : Bool, univ.expect fun p : Draw m =>
      w p.1 (second d p) * (boost m d * f p.1 (second d p)) *
        (boost m d * g p.1 (second d p))) =
        c / (m:ℂ) * ∑ i, ∑ j, w i j * f i j * g i j := by
  rw [Fintype.sum_bool,add_comm,← Mark.signed_identity hm]
  simp only [boost,Bool.false_eq_true,↓reduceIte,one_mul]
  rw [← draw_same hm,← draw_diff hm]

def picks (σ : Kinds k) (p : Draws m k) (j : Fin k) :=
  second (σ j) (p.1 j,p.2 j)
def factor (m : ℕ) (σ : Kinds k) := ∏ j, boost m (σ j)

theorem factor_cap (hm : 1 < m) (σ : Kinds k) : ‖factor m σ‖ ≤ (m:ℝ)^k := by
  rw [factor,norm_prod]
  have a : (1:ℝ) ≤ m := by exact_mod_cast hm.le
  have b : ∀ j, ‖boost m (σ j)‖ ≤ (m:ℝ) := by
    intro j
    rw [boost]
    split
    · rw [Mark.amplitude,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
        Real.sqrt_le_iff]
      exact ⟨by positivity,by nlinarith⟩
    rwa [norm_one]
  refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg (boost m (σ i))) (fun j _ => b j)).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_fin]

end T5
end HH
