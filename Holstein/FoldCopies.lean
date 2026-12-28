module

public import Holstein.FoldBuffer

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Fold

open Word Matrix

variable {P : Type} [Fintype P]

theorem sq_sum (x : ℂ) (p : ‖x‖^2 ≤ 2) :
    conj (↑(√(2-‖x‖^2))) * ↑(√(2-‖x‖^2)) + conj (conj x) * conj x = (2:ℂ) := by
  rw [Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt (sub_nonneg.mpr p),
      starRingEnd_self_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast;ring

theorem pad_square (p : P → ℂ) (a : Side P) (h : ∀ i, ‖p i‖^2 ≤ 2) :
    seam (padLeft p a) (padLeft p a) = (2:ℂ) • seam a a := by
  rw [seam,Fintype.sum_prod_type,seam,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [padLeft,↓reduceIte,
    Bool.false_eq_true,twin_smul]
  erw [← add_smul,sq_sum _ (h i)]

end Fold
end HH
