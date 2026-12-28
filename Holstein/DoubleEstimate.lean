module

public import Holstein.DoubleFirst
public import Holstein.ShardMixed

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


open Needle
include u n a q t

theorem paid [Fintype E] (deg : ∀ D, (touch M.g D).card ≤ 6*D.card)
    (y : M.Y = touch M.g C) (s : R ⊆ C) (p : A ⊆ C \ R)
    (e : ε * charge S.D ≤ Fold.accuracy (background S.D) (Fold.margin S.D.c))
    (x : E → ℂ) (b : ∀ i, ‖x i‖ ≤ 1/2)
    (v : M.Outside x) (o : ∀ i, (M.g i).1 ∈ R → x i = 0) :
    ‖mob (fun T => share M.g (A ∪ T) S z x) R‖ ≤
      background S.D ^ C.card * ((Fold.margin S.D.c/(2*background S.D))^196)^R.card := by
  have h : M.Y.card ≤ 6*C.card := y ▸ deg C
  have w := valid u n a
  have d : Disjoint A R := disjoint_left.mpr fun _ i j => (mem_sdiff.mp (p i)).2 j
  have j (T) (r : T ⊆ R) :
      share M.g (A ∪ T) S z x =
        Fold.pairTrace (M.tuned A S z x) (Fold.padRight (M.varied A S z R T)) := by
    have k : A ∪ T ⊆ C := union_subset (p.trans sdiff_subset) (r.trans s)
    rw [M.verified A S z q t x v o d w r,y]
    exact extend_share _ _ _ _ _ _ w (touch_sub _ k)
  have G : 0 < background S.D := zero_lt_one.trans_le (bg_ge _)
  rw [mob_eq j]
  refine Fold.estimate _ (fun T => Fold.padRight (M.varied A S z R T)) R
    (M.element A S z) (M.backdrop A S z R) ?_ (by positivity) (by positivity)
    (M.tuned_norm A S z u n a q t h x b) (M.last_norm A S z u n a q h) ?_
  · intro T r U i
    rw [Fold.pad_origin,M.matrix A S z q t r i]
  intro i k
  exact Fold.cross_bound (fun j b => (M.switch A S z u n a q k (M.row_size deg i) j b).trans e)

end Shard.Board
end HH
