module

public import Holstein.BoughSwitch
public import Holstein.DoubleEstimate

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
variable {ε : ℝ} (u : Accurate S ε) (n : Neat M.g) (a : Within (radius S.D) z)
    (q : M.Good R) (t : 0 < S.t) {C : Finset V} (size : M.Y.card ≤ 6*C.card)


include u n a q size t in
theorem stacked (x : E → ℂ) (b : ∀ i, |(x i).im| ≤ 1/2)
    (p : M.Outside x)
    (c : ℂ) (y : ‖c‖ ≤ limit S.D ^ (2*M.Y.card))
    (w : V → Bool → ℂ)
    (l : ∀ i ∈ R, ∀ j, ‖w i j‖ ≤ 64 ∧ ‖w i j - 1‖ ≤ 64*(ε*limit S.D))
    (F : Finset V → ℂ)
    (j : ∀ T ⊆ R, F T = Bough.draw M.g (A ∪ T) M.Y S z x *
      (c * ∏ i ∈ R, w i (Fold.bit T i)))
    {r : ℝ} (o : 0 ≤ r) (e : ∀ _i ∈ R, ε * charge S.D ≤ r^2/4) :
    ‖mob F R‖ ≤ background S.D ^ C.card * r^R.card := by
  have h (T) (m : T ⊆ R) :
      F T = Fold.pairTrace (M.exposed A S z x c)
        (Fold.padRight (M.variableSide A S z w R T)) := by
    change F T = Fold.pairTrace (M.exposed A S z x c)
      (scaled (∏ i ∈ R, w i (Fold.bit T i)) (Fold.padRight (M.panel false (A ∪ T) S z)))
    rw [j T m,exposed,pair_scale,starRingEnd_self_apply,
      M.bough_pair _ _ _ t x _ (M.left A q m) p,mul_comm]
  have G : 0 < background S.D := zero_lt_one.trans_le (bg_ge _)
  rw [mob_eq h]
  refine Fold.estimate _ (fun T => Fold.padRight (M.variableSide A S z w R T)) R
    (M.localPair A S z w) (M.backdrop A S z R) ?_ o (by positivity)
    (M.exposed_norm A S z u n a q t size x b c y) (M.last_norm A S z u n a q size) ?_
  · intro T r U i
    rw [Fold.pad_origin,M.varying A S z w q t r i]
  intro i k
  exact Fold.cross_bound (fun j b => (M.switch_weight A S z u n a q w k (l i k) j b).trans (e i k))

end Shard.Board
end HH
