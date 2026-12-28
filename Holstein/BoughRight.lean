module

public import Holstein.BoughArmed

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


variable (d : V → Bool → ℂ)
def variableSide (R T : Finset V) :=
  scaled (∏ i ∈ R, d i (Fold.bit T i)) (M.panel false (A ∪ T) S z)

def localPair (i : V) (b c : Bool) := conj (d i b) * d i c *
  M.duo false {i} (pick A i b) (pick A i c) S z

variable (u : M.Good R) (t : 0 < S.t)
include u t

theorem varying (r : T ⊆ R) (s : U ⊆ R) :
    Fold.pairTrace (M.variableSide A S z d R T) (M.variableSide A S z d R U) =
      M.backdrop A S z R * ∏ i ∈ R, M.localPair A S z d i (Fold.bit T i) (Fold.bit U i) := by
  have d : (∏ i ∈ M.centers \ R, M.duo false {i} (A ∪ T) (A ∪ U) S z) = M.backdrop A S z R :=
    prod_congr rfl fun i h => M.localize false _ _ S z
      (M.away A u r (mem_sdiff.mp h).2) (M.away A u s (mem_sdiff.mp h).2)
  have f : (∏ i ∈ R, M.duo false {i} (A ∪ T) (A ∪ U) S z) =
      ∏ i ∈ R, M.duo false {i} (pick A i (Fold.bit T i)) (pick A i (Fold.bit U i)) S z :=
    prod_congr rfl fun i _ =>
      M.localize false _ _ S z (M.picked A u r i) (M.picked A u s i)
  rw [variableSide,variableSide,pair_scale,pair _ _ _ _ _ _ t,many,← prod_sdiff u.seen,d,f]
  simp only [localPair,map_prod,prod_mul_distrib]
  ring

end Shard.Board
end HH
