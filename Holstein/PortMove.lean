module

public import Holstein.PortClock

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Port

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Phase.Color

variable {m k : ℕ} {t : Fin k → ℝ} {v : Fin k → Letter} {c h R : ℝ}
    {M : Op (Spins (Fin m))} {x : Fin k → Fin m}


theorem cov_pause (p : Equiv.Perm (Fin m)) (c h u : ℝ) :
    Cov (config (fun _ => p)) (pause m c h u) (pause m c h u) :=
  same_heat _ _ _

theorem cov_forward (p : Equiv.Perm (Fin m)) (c h : ℝ) (t : Fin k → ℝ)
    (v : Fin k → Letter) (x : Fin k → Fin m) :
    Cov (config (fun _ => p)) (forward c h t v x) (forward c h t v (p ∘ x)) := by
  induction k with
  | zero => simp only [forward,List.ofFn_zero,List.prod_nil];exact Cov.one _
  | succ k ih =>
    have e : Cov (config (fun _ => p)) (unit (v 0) (x 0)) (unit (v 0) (p (x 0))) :=
      single_entry (fun _ => p) ((v 0).1,x 0) _
    simp only [forward,List.ofFn_succ,List.prod_cons]
    exact ((cov_pause p c h (t 0)).mul e).mul
      (ih (t ∘ Fin.succ) (v ∘ Fin.succ) (x ∘ Fin.succ))

theorem raw_cov (u : central M) (p : Equiv.Perm (Fin m)) (c h : ℝ) (t : Fin k → ℝ)
    (v : Fin k → Letter) (x : Fin k → Fin m) :
    raw c h M t v (p ∘ x) = raw c h M t v x := by
  exact congrArg (· / _) (((cov_pause p c h (idle t)).mul (u p)).mul (cov_forward p c h t v x)).tr

theorem charged (c h : ℝ) (t : Fin k → ℝ) (v : Fin k → Letter) (x : Fin k → Fin m) :
    Shifts (forward c h t v x) (Moment.total (List.ofFn v)) := by
  induction k with
  | zero => exact unit_shift _
  | succ k ih =>
    have a : Shifts (pause m c h (t 0)) 0 := heat_neutral _ _ _
    have b := (a.mul (single_shift (v 0) (x 0))).mul
      (ih (t ∘ Fin.succ) (v ∘ Fin.succ) (x ∘ Fin.succ))
    rw [zero_add] at b
    rw [forward,List.ofFn_succ,List.prod_cons,List.ofFn_succ,total_cons]
    exact b

theorem vanish {n : ℤ} (a : Shifts M n) (d : n ≠ -Moment.total (List.ofFn v))
    (c h : ℝ) (t : Fin k → ℝ) (x : Fin k → Fin m) : raw c h M t v x = 0 := by
  have b : Shifts (pause m c h (idle t)) 0 := heat_neutral _ _ _
  rw [raw,trace_vanish ((b.mul a).mul (charged c h t v x)) (by omega),zero_div]

end Port
end HH
