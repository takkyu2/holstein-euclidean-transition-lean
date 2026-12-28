module

public import Holstein.PeriodPrice

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d N L : ℕ} [NeZero N] [NeZero L]


open Wall Wall.Model Tri

def Realized (R : Trial ρ₀) (f : Gas.Activities d N L) :=
  ∀ u ∈ zone (32*R.D.c), ∀ x,
    fullWeight R u x = ((exp (totalW R.D x) * f u x univ : ℝ):ℂ)

theorem balance (R : Run) [NeZero R.m] (s : 2*R.m < N)
    (r : R.D.r = Ratio d R.D.c R.D.x R.D.y R.D.s) (h : 3 ≤ L) (ht : 0 < R.t)
    {v : d ≤ 3} {f : Gas.Activities d N L} (a : Gas.Diagram R.D.c v (Gas.activities f))
    (b : Realized R f) (u : ℝ) (p : u ∈ zone (32*R.D.c)) :
    log (Z R d L u) / size (Sites d L) =
      (ensemble R.D.meet (Gas.remainder v (Gas.activities f)) u).pressure +
      offsetW R N d + fieldBase R.D*u := by
  let E := Gas.remainder v (Gas.activities f)
  let M := ensemble R.D.meet E u
  have z : 0 < normZ (M.energy univ) (fun _ => True) :=
    normZ_pos _ ⟨fun _ => (.sc,false,0),trivial⟩
  have y : Z R d L u = exp (base R N d L u) * normZ (M.energy univ) (fun _ => True) :=
    partition_match R s r h ht E u (fun x => by
      rw [b u p x]
      exact congrArg (fun q : ℝ => (↑(exp (totalW R.D x) * q) : ℂ)) (Gas.full_log a p x).symm)
  change _ = M.pressure + _ + _
  rw [y,log_mul (exp_pos _).ne' z.ne',log_exp,base,add_div,
    mul_div_cancel_left₀ _ (size_pos _).ne',Wall.Model.pressure]
  ring

end Period
end HH
