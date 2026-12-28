module

public import Holstein.ShiftPay

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] [Fintype S]
variable (M : Model V S) {A D : Finset V} {a : Phase.Color}
    {δ η K R w : ℝ} {p q : Dist (V → S)}

open scoped Classical

def feasible (a : Phase.Color) (δ : ℝ) : Set ((V → S) → ℝ) :=
  {u | (∀ x, 0 ≤ u x) ∧ (∑ x, u x = 1) ∧
    ∀ i, (∑ x, u x * (if M.col (x i) ≠ a then 1 else 0)) ≤ δ}

def goal (u : (V → S) → ℝ) :=
  (∑ x, Real.negMulLog (u x)) + ∑ x, u x * M.energy univ x

theorem goal_cont : Continuous M.goal := by
  unfold goal
  have a := Real.continuous_negMulLog
  fun_prop

theorem goal_law (p : Dist (V → S)) : M.goal p.w = M.payoff univ p := by
  simp only [goal,payoff,info,cyl_full,Dist.avg,Real.negMulLog,neg_mul,mul_neg]

omit [AddCommGroup V] in
theorem feasible_law : p.w ∈ M.feasible a δ ↔ M.Concentrated univ a δ p := by
  simp [feasible,p.nn,p.total,Concentrated,Dist.prob,Dist.avg]

omit [AddCommGroup V] in
theorem compact (a : Phase.Color) (δ : ℝ) : IsCompact (M.feasible a δ) := by
  have h : IsClosed (M.feasible a δ) := by
    unfold feasible
    simp only [Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const))
  apply (isCompact_univ_pi (s:=fun _ : V → S => Set.Icc (0:ℝ) 1)
    (fun _ => isCompact_Icc)).of_isClosed_subset h
  intro u g x _
  exact ⟨g.1 x,(single_le_sum (f:=u) (fun i _ => g.1 i) (mem_univ x)).trans_eq g.2.1⟩

omit [AddCommGroup V] in
theorem available (v : ∃ s, M.col s = a) (h : 0 ≤ δ) : (M.feasible a δ).Nonempty := by
  obtain ⟨s,e⟩ := v
  refine ⟨(Dist.stone (fun _ : V => s)).w,(M.feasible_law).mpr ?_⟩
  intro i _
  simpa [Dist.prob,Dist.at_stone,e] using h

def Maximizer (a : Phase.Color) (δ : ℝ) (p : Dist (V → S)) :=
  M.Concentrated univ a δ p ∧ ∀ q, M.Concentrated univ a δ q →
    M.payoff univ q ≤ M.payoff univ p

theorem maximizer (v : ∃ s, M.col s = a) (h : 0 ≤ δ) :
    ∃ p, M.Maximizer a δ p := by
  obtain ⟨u,t,k⟩ := (M.compact a δ).exists_isMaxOn (M.available v h) M.goal_cont.continuousOn
  let p : Dist (V → S) := ⟨u,t.1,t.2.1⟩
  refine ⟨p,(M.feasible_law).mp t,fun q e => ?_⟩
  rw [← M.goal_law,← M.goal_law]
  exact k (M.feasible_law.mpr e)

end Model

end Wall
end HH
