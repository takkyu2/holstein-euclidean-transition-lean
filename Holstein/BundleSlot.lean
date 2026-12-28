module

public import Holstein.Bundle

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bundle

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port

variable {V I R : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [CommSemiring R]


def slot (v : V) (A : Matrix I I R) := pack (fun w => if v = w then A else 1)

omit [Fintype I] in
theorem slot_entry (v : V) (A : Matrix I I R) (x y : V → I) :
    slot v A x y = A (x v) (y v) * ∏ w ∈ univ.erase v,
      (1:Matrix I I R) (x w) (y w) := by
  rw [slot,pack_apply,← mul_prod_erase _ _ (mem_univ v),ite_eq_left rfl]
  congr 1
  exact prod_congr rfl fun w e => by rw [ite_eq_right (Ne.symm (mem_erase.mp e).1)]

omit [Fintype I] in
theorem slot_sum (v : V) (A B : Matrix I I R) :
    slot v (A+B) = slot v A + slot v B := by
  ext i j
  simp only [slot_entry,Matrix.add_apply,add_mul]

omit [Fintype I] in
theorem slot_smul {K : Type} [SMul K R] [IsScalarTower K R R] (v : V)
    (s : K) (A : Matrix I I R) : slot v (s • A) = s • slot v A := by
  ext i j
  simp only [slot_entry,Matrix.smul_apply,smul_mul_assoc]

omit [Fintype I] in
theorem slot_one (v : V) : slot v (1:Matrix I I R) = 1 := by simp [slot,pack_one]

theorem slot_mul (v : V) (A B : Matrix I I R) :
    slot v (A*B) = slot v A * slot v B := by
  rw [slot,slot,slot,pack_mul]
  congr 1
  funext w
  split <;> simp

theorem independent {v w : V} (d : v ≠ w) (A B : Matrix I I R) :
    Commute (slot v A) (slot w B) := by
  unfold Commute SemiconjBy slot
  rw [pack_mul,pack_mul]
  congr 1
  funext x
  by_cases k : v = x
  · subst x;simp [Ne.symm d]
  simp [k]

end Bundle
end HH
