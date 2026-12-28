module

public import Holstein.VacCost

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Vacancy

open Heat Flow Matrix Word Kubo
variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}
    {x : Site X} {e : Edge X} {b : Bool}

theorem check (i : Ion K) : charge i ≤ mode true i ∧ mode false i + charge i ≤ 1 := by
  rcases i with ⟨⟨a,b⟩,j⟩
  cases a <;> cases b <;> norm_num [mode,charge,sign]

def localCharge (x : Site X) (v : Vec (Basis X K)) := mean v (fun i => charge (i x))

theorem upper (x : Site X) (v : Vec (Basis X K)) :
    localCharge x v ≤ mass (loc x (switch true K) *ᵥ v) := by
  rw [measure]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (check _).1 (sq_nonneg _)

theorem lower (x : Site X) (v : Vec (Basis X K)) (h : mass v = 1) :
    mass ((loc x (switch true K))ᵀ *ᵥ v) ≤ 1 - localCharge x v := by
  rw [loc_T,reverse,measure,le_sub_iff_add_le,localCharge,mean,mean,← sum_add_distrib,← h]
  refine sum_le_sum fun i _ => ?_
  rw [← add_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (check _).2

theorem warm_site (z : Rows w D) (b : 0 ≤ β) (u : Resolves (ham K w t μ) U) (x : Site X) :
    Heat.average (ham K w t μ) U β (fun i => localCharge x (U i)) ≤
      1 - deficit (β * price D t μ) := by
  refine occupation (ham_sym ..) u b ((small true K).loc' x) (cost z x K t μ)
    (av_le _ _ _ fun i => upper x (U i)) ?_
  refine (av_le _ _ _ (fun i => lower x (U i) (u.1.mass_eq i))).trans_eq ?_
  rw [av_sub,av_const]

end Vacancy
end HH
