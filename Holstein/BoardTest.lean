module

public import Holstein.BoardChoice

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


def fixed := scaled (conj (∏ i ∈ M.Y, tax M.g A S z i)) (M.panel true A S z)

def varied (R T : Finset V) :=
  scaled (∏ i ∈ R, M.factor S z i (Fold.bit T i)) (M.panel false (A ∪ T) S z)

def backdrop (R : Finset V) := ∏ i ∈ M.centers \ R, M.duo false {i} A A S z

def element (i : V) (b c : Bool) := conj (M.factor S z i b) * M.factor S z i c *
  M.duo false {i} (pick A i b) (pick A i c) S z

variable (u : M.Good R) (t : 0 < S.t)
include u t

theorem realize (a : Disjoint A R) (v : Valid M.g S z) (r : T ⊆ R) :
    Fold.pairTrace (M.fixed A S z) (M.varied A S z R T) = total M.g (A ∪ T) M.Y S z := by
  rw [fixed,varied,pair_scale,starRingEnd_self_apply,
    adjust _ _ _ _ (a.mono_right r) v r,glue _ _ _ _ _ t (M.left A u r),total,mul_comm]

theorem matrix (r : T ⊆ R) (s : U ⊆ R) :
    Fold.pairTrace (M.varied A S z R T) (M.varied A S z R U) =
      M.backdrop A S z R * ∏ i ∈ R, M.element A S z i (Fold.bit T i) (Fold.bit U i) := by
  have d : (∏ i ∈ M.centers \ R, M.duo false {i} (A ∪ T) (A ∪ U) S z) = M.backdrop A S z R :=
    prod_congr rfl fun i h => M.localize false _ _ S z
      (M.away A u r (mem_sdiff.mp h).2) (M.away A u s (mem_sdiff.mp h).2)
  have f : (∏ i ∈ R, M.duo false {i} (A ∪ T) (A ∪ U) S z) =
      ∏ i ∈ R, M.duo false {i} (pick A i (Fold.bit T i)) (pick A i (Fold.bit U i)) S z :=
    prod_congr rfl fun i _ =>
      M.localize false _ _ S z (M.picked A u r i) (M.picked A u s i)
  rw [varied,varied,pair_scale,pair _ _ _ _ _ _ t,many,← prod_sdiff u.seen,d,f]
  simp only [element,map_prod,prod_mul_distrib]
  ring

end Shard.Board
end HH
