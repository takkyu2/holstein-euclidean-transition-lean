module

public import Holstein.Exposure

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

variable {r : Equiv.Perm S} {e : V × V}

theorem mean_exposure (h : M.Control K R η r) (u : M.Concentrated D a δ p)
    (v : M.OnRim D a δ q) (g : e ∈ M.leaves D) :
    (splice p q D).avg (fun x => M.expense x e) +
    (splice (turnLaw r p) q D).avg (fun x => M.expense x e) ≤
      2 * (quarter K a + 2*R*δ) := by
  let z := splice p q D
  have k : z.avg (fun x => M.expense x e) +
      (splice (turnLaw r p) q D).avg (fun x => M.expense x e) ≤
      z.avg (fun x => 2*(quarter K a + R * (M.miss a (x e.1) + M.miss a (x (dst e))))) := by
    unfold z
    rw [splice_avg,splice_avg,splice_avg,turnLaw,Dist.pushed,← p.add]
    apply p.le
    intro x _
    rw [← q.add]
    exact q.le fun y _ => M.one_exposure h g a x y
  refine k.trans ?_
  rw [z.scale,z.add,z.const,z.scale,z.add]
  have s := add_le_add (M.local_exposure u v g e.1 (by simp))
    (M.local_exposure u v g (dst e) (by simp))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left s h.nn).trans_eq (by ring))) (by norm_num)

def cutCost (D : Finset V) (p : Dist (V → S)) :=
  p.avg fun x => ∑ e ∈ M.leaves D, M.expense x e

theorem averaged_cost (h : M.Control K R η r) (u : M.Concentrated D a δ p)
    (v : M.OnRim D a δ q) :
    M.cutCost D (splice p q D) + M.cutCost D (splice (turnLaw r p) q D) ≤
      2*(quarter K a + 2*R*δ) * M.area D := by
  rw [cutCost,cutCost,Dist.sum,Dist.sum,← sum_add_distrib]
  exact (sum_le_sum fun _ g => M.mean_exposure h u v g).trans_eq
    (by rw [sum_const,nsmul_eq_mul,area,mul_comm])

theorem pasted_payoff (h : M.collar η) (D : Finset V) (p q : Dist (V → S)) :
    M.payoff D p + M.payoff Dᶜ q ≤ M.payoff univ (splice p q D) +
      M.cutCost D (splice p q D) + 2*η*M.area D := by
  have w := p.le fun x _ => q.le fun y _ => M.pasted h D x y
  simp only [Dist.add,Dist.const] at w
  rw [payoff,payoff,payoff,splice_entropy,splice_avg,cutCost,splice_avg]
  linarith only [w]

end Model

end Wall
end HH
