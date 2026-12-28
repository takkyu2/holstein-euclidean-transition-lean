module

public import Holstein.PortProbe

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Port

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Phase.Color

variable {m k : ℕ} {t : Fin k → ℝ} {v : Fin k → Letter}
    (D : Book ρ₀) (a : Color) (u : ℂ) (θ : ℝ)


def entry (D : Book ρ₀) (t : Fin k → ℝ) (v : Fin k → Letter) (x : Fin k → Fin m)
    (M : COp (Spins (Fin m))) :=
  trace (complexify (pause m D.c (D.h m) (idle t)) * M *
    complexify (forward D.c (D.h m) t v x))

theorem paint_value (t : Fin k → ℝ) (v : Fin k → Letter) (x : Fin k → Fin m)
    (n : ℤ) (b : Bool) :
    (partAt D m:ℂ)⁻¹ * entry D t v x (paint m D a u n b) = report D a u n t v x b := by
  rw [entry,paint,← cMul,← cMul,cTrace,report,raw,Complex.ofReal_div,div_eq_inv_mul]
  rfl

theorem read_value (t : Fin k → ℝ) (v : Fin k → Letter) (x : Fin k → Fin m) :
    entry D t v x (probe m D a u θ) = result D a u θ t v x := by
  rw [spectrum]
  let f := fun n => wave θ n / anchor D a u *
    (report D a u n t v x false + (report D a u n t v x true:ℂ) * Complex.I)
  trans ∑ n ∈ modes m, f n
  · have r := paint_value D a u t v x
    simp only [entry] at r
    simp only [entry,mul_smul_comm,smul_mul_assoc,trace_smul,smul_eq_mul,Finset.mul_sum,
      Finset.sum_mul,trace_sum,Matrix.mul_add,Matrix.add_mul,trace_add]
    refine sum_congr rfl fun n _ => ?_
    simp only [f,← r]
    ring
  let z := -Moment.total (List.ofFn v)
  have i (n : ℤ) (d : n ≠ z) : f n = 0 := by
    simp [f,other D a u (v:=v) d]
  by_cases w : z ∈ modes m
  · rw [sum_eq_single_of_mem z w (fun n _ b => i n b)]
    exact (ite_eq_left w).symm
  rw [sum_eq_zero (fun n e => i n (ne_of_mem_of_not_mem e w))]
  exact (ite_eq_right w).symm

end Port
end HH
