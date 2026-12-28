module

public import Holstein.SheetIsing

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


open Wall.Model

omit [NeZero N] [NeZero S.m] in
theorem soft_energy (p : Panel d N L false S v) (x : Config d N L) (u : ℝ) :
    (Ising p u).energy univ x = (Ising p 0).energy univ x +
      u * ∑ i, Wall.Model.signal (x i).1 := by
  simp only [Ising,modelCost,Wall.Model.energy,Wall.Model.bodies,shiftSite,add_zero,sum_add_distrib,
    zero_mul,zero_add,Finset.mul_sum,full_inner,links,Wall.Model.expense]
  ring

omit [NeZero N] [NeZero S.m] in
theorem soft_share (p : Panel d N L false S v) (x : Config d N L) :
    Tendsto (fun u => Wall.share ((Ising p (-u)).energy univ) (fun _ => True) x) atTop
      (𝓝 (Wall.share ((Ising p 0).energy univ) (keep (some false)) x)) := by
  let s := ∑ i, Wall.Model.signal (x i).1
  unfold Wall.share
  simp only [↓reduceIte]
  by_cases h : keep (some false) x
  · have j : ∀ i, Wall.Model.signal (x i).1 = 0 :=
      fun i => ite_eq_right ((h i).resolve_left (by decide))
    rw [ite_eq_left h]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [soft_energy p x (-u)];simp [j]
  rw [ite_eq_right h]
  have b : 0 < s := by
    have z : ∃ i, (x i).1 = .sc := by simpa [keep] using h
    obtain ⟨i,e⟩ := z
    exact sum_pos' (fun _ _ => by unfold Wall.Model.signal;split <;> norm_num)
      ⟨i,mem_univ _,by simp [Wall.Model.signal,e]⟩
  have k := tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const b)
  refine Real.tendsto_exp_atBot.comp ?_
  refine ((tendsto_atBot.2 (fun r => ?_)) : Tendsto (fun u => (Ising p (-u)).energy univ x) atTop atBot)
  filter_upwards [k.eventually (eventually_le_atBot (r-(Ising p 0).energy univ x))] with u y
  change -(u*s) ≤ _ at y
  rw [soft_energy,neg_mul]
  exact (le_sub_iff_add_le'.mp y)

end Sheet
end HH
