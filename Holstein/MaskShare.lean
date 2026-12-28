module

public import Holstein.MaskElectron
public import Holstein.TriTail

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d N L : ℕ} [NeZero N] [NeZero L]

open Wall Wall.Model Tri

theorem share_trace (R : Run) [NeZero R.m] (s : 2*R.m < N)
    (r : R.D.r = Ratio d R.D.c R.D.x R.D.y R.D.s) (h : 3 ≤ L) (ht : 0 < R.t)
    {b : d ≤ 3} {f : Gas.Activities d N L} (a : Gas.Diagram R.D.c b (Gas.activities f))
    (i : Realized R f) (u : ℝ) (p : u ∈ zone (32*R.D.c)) (x : Config d N L) :
    (massW R (u/slope R.D) x : ℂ) * fullWeight R u x =
      ((Z R d L u * (law R.D.meet (Gas.remainder b (Gas.activities f)) u).w x : ℝ) : ℂ) := by
  let E := Gas.remainder b (Gas.activities f)
  let M := ensemble R.D.meet E u
  have y (z) : fullWeight R u z =
      ↑(exp (totalW R.D z) * exp (∑ j, E u (shiftSite j z))) := by
    rw [i u p z]
    exact congrArg (fun q : ℝ => (↑(exp (totalW R.D z) * q) : ℂ)) (Gas.full_log a p z).symm
  rw [boltzmann R r h E u x (y x),partition_match R s r h ht E u y]
  have n := normZ_pos (M.energy univ) (Tri.available d N L)
  change _ = (↑(exp _ * normZ (M.energy univ) (fun _ => True) *
    (share (M.energy univ) (fun _ => True) x / normZ (M.energy univ) (fun _ => True))) : ℂ)
  rw [share,ite_eq_left trivial,mul_assoc,mul_div_cancel₀ _ n.ne']

end Period
end HH
