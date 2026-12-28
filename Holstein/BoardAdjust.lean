module

public import Holstein.BoardNorm

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard.Board

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (M : Board V E)
    (A : Finset V) {R T U : Finset V} (S : Trial ρ₀) (z : V → Sew.Tag)


def rowSet (i : V) := M.Y.filter fun e => (M.g e).1 = i

def boost (v : V) := ∏ i ∈ M.rowSet v, correction M.g S z i
def factor (v : V) (j : Bool) := if j then M.boost S z v else 1

theorem chosen (t : T ⊆ R) :
    ∏ v ∈ R, M.factor S z v (Fold.bit T v) =
      ∏ e ∈ M.Y with (M.g e).1 ∈ T, correction M.g S z e := by
  have b (v) : M.factor S z v (Fold.bit T v) =
      if v ∈ T then M.boost S z v else 1 := by simp [Fold.bit,factor]
  simp only [b,prod_ite_mem,inter_eq_right.mpr t,boost,rowSet]
  exact Finset.prod_fiberwise_eq_prod_filter M.Y T (fun i => (M.g i).1) _

theorem adjust (a : Disjoint A T) (v : Valid M.g S z) (t : T ⊆ R) :
    (∏ i ∈ M.Y, tax M.g A S z i) * (∏ i ∈ R, M.factor S z i (Fold.bit T i)) =
      ∏ i ∈ M.Y, tax M.g (A ∪ T) S z i := by
  rw [chosen _ _ _ t,prod_filter,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases u : (M.g i).1 ∈ T
  · have k := disjoint_right.mp a u
    simp [tax,u,k,correction,v i]
  simp [tax,u]

end Shard.Board
end HH
