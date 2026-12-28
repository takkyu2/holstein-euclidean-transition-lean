module

public import Holstein.BundlePad

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bundle

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]


theorem sum_real {J I : Type} (s : Finset J) (A : J → Op I) :
    complexify (∑ j ∈ s, A j) = ∑ j ∈ s, complexify (A j) := by
  ext i j
  simp only [complexify,Matrix.map_apply,Matrix.sum_apply,Complex.ofReal_sum]

theorem scale_real {I : Type} (z : ℝ) (A : Op I) :
    complexify (z • A) = (z:ℂ) • complexify A := by
  ext i j
  simp only [complexify,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul]

theorem complex_sub {I : Type} (A B : Op I) :
    complexify (A-B) = complexify A - complexify B := by
  ext i j
  simp [complexify]

theorem complex_neg {I : Type} (A : Op I) :
    complexify (-A) = -complexify A := by
  ext i j
  simp [complexify]

omit [Fintype I] in
theorem slot_real (v : V) (A : Op I) :
    complexify (slot v A) = slot v (complexify A) := by
  rw [slot,pack_real,slot]
  congr 1
  funext w
  split <;> simp [cIdentity]

omit [Fintype I] [DecidableEq I] in
theorem of_average {m : ℕ} [NeZero m] (b z w : ℝ)
    (h : w = b * z * m) (f : Fin m → Op I) :
    (w:ℂ) • univ.expect (fun j => complexify (f j)) =
      b • complexify (z • ∑ j, f j) := by
  ext i j
  have e (g : Fin m → COp I) :
      univ.expect g i j = univ.expect (fun x => g x i j) := by
    simp only [Finset.expect,Matrix.smul_apply,Matrix.sum_apply]
  simp only [Matrix.smul_apply,e,Fintype.expect_eq_sum_div_card,complexify,Matrix.map_apply,
    Matrix.sum_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sum,
    Fintype.card_fin,h,Complex.ofReal_natCast]
  have p : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp

end Bundle
end HH
