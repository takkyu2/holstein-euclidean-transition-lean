module

public import Holstein.BundleHeat

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bundle

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port

variable {I P : Type} [Fintype I] [DecidableEq I] [Fintype P] {m k : ℕ}


theorem ordered_sum (f : Fin k → P → COp I) :
    (List.ofFn fun j => ∑ p, f j p).prod =
      ∑ x : Fin k → P, (List.ofFn fun j => f j (x j)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    let g (x : Fin (k+1) → P) := (List.ofFn fun j => f j (x j)).prod
    let e := Fin.consEquiv (fun _ : Fin (k+1) => P)
    rw [← Fintype.sum_equiv e (fun p => g (e p)) g (fun _ => rfl),Fintype.sum_prod_type]
    simp only [g,e,Fin.consEquiv_apply,List.ofFn_succ,List.prod_cons,Fin.cons_zero,Fin.cons_succ]
    rw [ih (fun j => f j.succ),Finset.sum_mul]
    simp only [Finset.mul_sum]

theorem ordered_avg (f : Fin k → Fin m → COp I) :
    (List.ofFn fun j => univ.expect (f j)).prod =
      univ.expect (fun x : Fin k → Fin m => (List.ofFn fun j => f j (x j)).prod) := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero,List.prod_nil]
    exact (expect_const univ_nonempty _).symm
  | succ k ih =>
    let g (x : Fin (k+1) → Fin m) := (List.ofFn fun j => f j (x j)).prod
    let e := Fin.consEquiv (fun _ : Fin (k+1) => Fin m)
    rw [← Fintype.expect_equiv e (fun p => g (e p)) g (fun _ => rfl),
      ← univ_product_univ,expect_product]
    simp only [g,e,Fin.consEquiv_apply,List.ofFn_succ,List.prod_cons,Fin.cons_zero,Fin.cons_succ]
    simp_rw [← mul_expect,← ih (fun j => f j.succ)]
    rw [← expect_mul]

theorem ordered_weight (f : Fin k → COp I) (u : Fin k → ℂ) :
    (List.ofFn fun j => u j • f j).prod = (∏ j, u j) • (List.ofFn f).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ]
    rw [ih (fun j => f j.succ) (fun j => u j.succ),smul_mul_assoc,mul_smul_comm,smul_smul]

omit [DecidableEq I] in
theorem mean_trace (f : P → COp I) :
    trace (univ.expect f) = univ.expect (fun p => trace (f p)) := by
  unfold Finset.expect
  rw [trace_smul,trace_sum]

end Bundle
end HH
