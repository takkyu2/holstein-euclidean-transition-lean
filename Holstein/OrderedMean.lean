module

public import Holstein.Individual

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace EndTrace

open Matrix Heat Flow Word

variable {I : Type} [Fintype I] [DecidableEq I] {k m : ℕ}

theorem ordered_mean (f : Fin k → Fin m → Op I) :
    univ.expect (fun x : Fin k → Fin m => (List.ofFn fun j => f j (x j)).prod) =
      (List.ofFn fun j => univ.expect (f j)).prod := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero,List.prod_nil]
    exact expect_const univ_nonempty _
  | succ k ih =>
    let g (x : Fin (k+1) → Fin m) := (List.ofFn fun j => f j (x j)).prod
    let e := Fin.consEquiv (fun _ : Fin (k+1) => Fin m)
    rw [← Fintype.expect_equiv e (fun p => g (e p)) g (fun _ => rfl),
      ← univ_product_univ,expect_product]
    simp only [g,e,Fin.consEquiv_apply,List.ofFn_succ,List.prod_cons,Fin.cons_zero,Fin.cons_succ]
    simp_rw [← mul_expect,ih (fun j => f j.succ)]
    rw [← expect_mul]

omit [DecidableEq I] in
theorem trace_mean {J : Type} [Fintype J] (f : J → Op I) :
    univ.expect (fun i => trace (f i)) = trace (univ.expect f) := by
  unfold Finset.expect
  rw [trace_smul,trace_sum]

theorem avg_complex {J : Type} [Fintype J] (f : J → ℝ) :
    univ.expect (fun i => (f i:ℂ)) = (univ.expect f:ℝ) := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  push_cast
  rfl

def row (m : ℕ) (h : ℝ) (z : Visit Unit) (i : Fin m) :=
  insertSpin (fun _ => 1) h (specify z i)

def wordTime (b : ℝ) (z : Fin k → Visit Unit) := b + (List.ofFn (fun j => (z j).dt)).sum

def wordWeight (z : Fin k → Visit Unit) :=
  (List.ofFn (fun j => exactAmp (z j).s (z j).r (z j).lag)).prod

def blended (h b : ℝ) (B : TestOp m) (z : Fin k → Visit Unit) : ℂ :=
  ((wordWeight z * trace (kernel (completeCell (Fin m) h) b * B *
      (List.ofFn (fun j => univ.expect (row m h (z j)))).prod) /
    Z (completeCell (Fin m) h) (frame (completeCell (Fin m) h)) (wordTime b z) : ℝ) : ℂ)

theorem average_formula (h b : ℝ) (B : TestOp m) (z : Fin k → Visit Unit) :
    univ.expect (response h b B z) = blended h b B z := by
  have p (x : Fin k → Fin m) : response h b B z x =
      ((wordWeight z * trace (kernel (completeCell (Fin m) h) b * B *
        (List.ofFn fun j => row m h (z j) (x j)).prod) /
      Z (completeCell (Fin m) h) (frame (completeCell (Fin m) h)) (wordTime b z) : ℝ) : ℂ) := by
    simp only [response,normObservable,observable,schedule,durationSpin,weights,List.map_ofFn]
    rfl
  simp_rw [p]
  rw [avg_complex,← expect_div,← mul_expect,trace_mean,← mul_expect,
    ordered_mean (fun j => row m h (z j))]
  rfl

end EndTrace
end HH
