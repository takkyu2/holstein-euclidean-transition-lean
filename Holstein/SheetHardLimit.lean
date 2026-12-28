module

public import Holstein.SheetIsingCost
public import Holstein.SheetHard

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] [NeZero N] {v : ℝ}
    {S : Trial (some false)} [NeZero S.m]
    (p : Panel d N L false S v)


omit [NeZero S.m] in
theorem soft_prob (p : Panel d N L false S v) (P : Config d N L → Prop) :
    Tendsto (fun u => (boltz ((Ising p (-u)).energy univ) (fun _ => True)
      (available d N L)).prob P) atTop
      (𝓝 ((boltz ((Ising p 0).energy univ) (keep (some false))
        (Sheet.allowed d N L _)).prob P)) := by
  have k : Tendsto (fun u => normZ ((Ising p (-u)).energy univ) (fun _ => True)) atTop
      (𝓝 (normZ ((Ising p 0).energy univ) (keep (some false)))) :=
    tendsto_finsetSum _ (fun i _ => soft_share p i)
  unfold Dist.prob Dist.avg
  refine tendsto_finsetSum _ fun i _ => ?_
  exact ((soft_share p i).div k (normZ_pos _ (Sheet.allowed d N L _)).ne').mul_const _

omit [NeZero S.m] in
theorem hard_prob (p : Panel d N L false S v) (i j : Sites d L) :
    (boltz ((Ising p 0).energy univ) (keep (some false)) (Sheet.allowed d N L _)).prob
      (fun x => (x i).1 ≠ (x j).1) ≤ tolerance S.D.c := by
  refine le_of_tendsto (soft_prob p _) (Eventually.of_forall fun r => ?_)
  exact Sheet.agree p _ rfl rfl (ising_control p (-r)) (ising_strong p (-r)) i j

end Sheet
end HH
