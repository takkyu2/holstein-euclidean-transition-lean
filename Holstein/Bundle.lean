module

public import Holstein.PortGuard

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bundle

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port

variable {V I R : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [CommSemiring R]


def pack (F : V → Matrix I I R) : Matrix (V → I) (V → I) R :=
  of fun x y => ∏ v, F v (x v) (y v)

omit [DecidableEq V] [Fintype I] [DecidableEq I] in
theorem pack_apply (F : V → Matrix I I R) (x y) :
    pack F x y = ∏ v, F v (x v) (y v) := rfl

omit [DecidableEq I] in
theorem packed_trace (F : V → Matrix I I R) : trace (pack F) = ∏ v, trace (F v) := by
  exact (Fintype.prod_sum (fun v i => F v i i)).symm

omit [Fintype I] [DecidableEq V] in
theorem pack_one : pack (fun _ : V => (1 : Matrix I I R)) = 1 := by
  ext x y
  rw [Matrix.one_apply,pack_apply]
  by_cases g : x = y
  · subst y;simp
  obtain ⟨v,e⟩ := Function.ne_iff.mp g
  rw [ite_eq_right g]
  exact prod_eq_zero (mem_univ v) (by rw [Matrix.one_apply,ite_eq_right e])

omit [DecidableEq I] in
theorem pack_mul (F G : V → Matrix I I R) :
    pack F * pack G = pack (fun v => F v * G v) := by
  ext x y
  simp only [Matrix.mul_apply,pack_apply,Fintype.prod_sum,prod_mul_distrib]

theorem pack_list {k : ℕ} (F : Fin k → V → Matrix I I R) :
    (List.ofFn fun j => pack (F j)).prod =
    pack (fun v => (List.ofFn fun j => F j v).prod) := by
  induction k with
  | zero => simp only [List.ofFn_zero,List.prod_nil,pack_one]
  | succ k ih =>
    simp only [List.ofFn_succ,List.prod_cons]
    rw [ih (fun i => F i.succ),pack_mul]

omit [DecidableEq V] [Fintype I] [DecidableEq I] in
theorem pack_scale (g : V → R) (F : V → Matrix I I R) :
    pack (fun v => g v • F v) = (∏ v, g v) • pack F := by
  ext i j
  simp only [pack_apply,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib]

omit [DecidableEq V] [Fintype I] [DecidableEq I] in
theorem pack_real (F : V → Op I) :
    complexify (pack F) = pack (fun v => complexify (F v)) := by
  ext i j
  simp only [complexify,Matrix.map_apply,pack_apply,Complex.ofReal_prod]

end Bundle
end HH
