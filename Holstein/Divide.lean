module

public import Holstein.Patch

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

variable {f : V → V} {o : V} {labels : V → Phase.Color}

def seam (f : V → V) := M.links.filter fun e => f e.1 ≠ f (dst e)

omit [Fintype S] in
theorem stitch (f : V → V) (k : V → ℝ) :
    ∑ i, k i * M.area (patch f i) =
      ∑ e ∈ M.seam f, (k (f e.1) + k (f (dst e))) := by
  have t (i : V) : k i * M.area (patch f i) = ∑ _ ∈ M.leaves (patch f i), k i := by
    rw [area,sum_const,nsmul_eq_mul,mul_comm]
  simp only [t,leaves,seam,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => tax_sum f k

omit [Fintype S] in
theorem divide (f : V → V) (x : V → S) :
    M.energy univ x + (∑ e ∈ M.seam f, M.expense x e) =
      ∑ i, M.energy (patch f i) x := by
  simp only [energy,bodies,mem_univ,true_and,ite_true,sum_sub_distrib,patch_sum,inner,seam,sum_filter]
  have h : (∑ i, ∑ e ∈ M.links,
      if e.1 ∈ patch f i ∧ dst e ∈ patch f i then M.expense x e else 0) =
        (∑ e ∈ M.links, M.expense x e) -
        ∑ e ∈ M.links, if f e.1 ≠ f (dst e) then M.expense x e else 0 := by
    rw [sum_comm,← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [retained]
    split <;> ring
  rw [h]
  ring

theorem split_payoff (f : V → V) (p : Dist (V → S)) :
    M.payoff univ p + p.avg (fun x => ∑ e ∈ M.seam f, M.expense x e) ≤
      ∑ i, M.payoff (patch f i) p := by
  have k := entropy_parts p (patch f) univ
  rw [patch_cover] at k
  have g := p.eq (fun x _ => M.divide f x)
  rw [Dist.add,Dist.sum p univ] at g
  simp only [payoff,sum_add_distrib]
  linarith only [k,g]

end Model

end Wall
end HH
