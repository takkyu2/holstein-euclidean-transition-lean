module

public import Holstein.HalfTurn

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}
variable {d N L : ℕ} [NeZero L]
variable {E : Correction d N L} {u v : ℝ}
variable (p : Meeting c H x y s)

theorem strong (hc : 1000000 ≤ c) :
    (ensemble p E u).Strong (stiffness c s) (32*c) (tolerance c) 1 (c/10) := by
  intro i j h
  change i.1 ≠ j.1 at h
  have f := mul_le_mul_of_nonneg_left (allowed hc).2 (by linarith : 0 ≤ 32*c)
  obtain ⟨e,g⟩ := local_costs p
  refine le_trans ?_ (g (gap i j) i.1 j.1)
  change tax _ _ _ _ i.1 + tax _ _ _ _ j.1 + _ ≤ _
  rw [ite_eq_right h]
  unfold tax quarter
  split_ifs <;> first | linarith | grind

theorem collar (a : Small c E) (b : u ∈ zone (32*c)) :
    (ensemble p E u).collar 1 := by
  intro D z w h
  have g : ∑ i ∈ D, u*signal (z i).1 = ∑ i ∈ D, u*signal (w i).1 :=
    sum_congr rfl fun i hi => by rw [h i hi]
  simp only [bodies,ensemble,shiftSite,add_zero,sum_add_distrib,one_mul,g,add_assoc]
  exact add_le_add le_rfl (a.border u b D z w h)

theorem control (a : Small c E) (b : u ∈ zone (32*c)) :
    (ensemble p E u).Control (stiffness c s) (32*c) 1 (turn N) := by
  refine ⟨collar p a b,by linarith [p.cpos],fun i => by simp [turn],fun _ => rfl,
    fun z => ?_,edge_turn p,fun _ _ _ => edge_mean p _ _ _⟩
  simp only [ensemble,a.rotate _ b]
  rfl

theorem reflects (a : Small c E) (b : u ∈ zone (32*c)) :
    (ensemble p E u).Reflects (flip N) := by
  refine ⟨fun z => ?_,edge_flip p,fun i => ?_,fun i => ?_⟩
  · simp only [ensemble,a.reflect _ b]
    have k (i) : signal (swap i) = signal i := by cases i <;> rfl
    exact congrArg (fun t => u*t + E u z) (k _)
  · change swap i.1 = .cp ↔ i.1 = .cm
    cases i.1 <;> simp [swap]
  · change swap i.1 = .cm ↔ i.1 = .cp
    cases i.1 <;> simp [swap]

end Tri
end HH
