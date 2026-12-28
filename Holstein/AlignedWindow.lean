module

public import Holstein.AlignedPath
public import Holstein.AxialCorner

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard

open Macro Tri Wall Wall.Model
variable {d m : ℕ} [NeZero m] {c t k u v q z a b : ℝ}
variable {D : Junction}
variable {η : ℝ} {B : ℕ} [NeZero B]


def PairRise (d m : ℕ) [NeZero m] (c t k η amplitude : ℝ) :=
  ∀ᶠ n in atTop, ∀ (z : ℕ → Box d (phaseIndex n+3)) (j : ℕ),
    Hike z j → z 0 ≠ z j →
      amplitude * (1 - j^2 * η) ≤ pairing m t (beta c m t) (field m t k) (z 0) (z j)

theorem Crossing.pair_rise (w : Crossing d m t D u) (p : u < v)
    (h : v ∈ zone (32*D.c)) (y : 0 < η) (j : Adequate B η D.c) (l : Tight B (η/6)) :
    PairRise d m D.c t (tuned D m v) η (quantum D.s.2 ^ 2) := by
  let n := 2*(m+1)+1
  have r : 2*(m+1) < B*n :=
    (Nat.lt_succ_self _).trans_le (by
      simpa [n] using Nat.mul_le_mul_right n (show 1 ≤ B from NeZero.pos B))
  filter_upwards [w.diagram p.ne' h (N:=B*n) (by omega)] with i a z k o e
  have t' := (phase_shape i).1
  refine ge_of_tendsto (pairing_limit t' w.cold (z 0) (z k)) ?_
  filter_upwards [a.2] with K F
  obtain ⟨f,g,s,q⟩ := F
  let R : Run := ⟨D,m,K,t⟩
  have : NeZero R.m := inferInstanceAs (NeZero m)
  have H := Period.bare_average R r w.ratio t' w.hop g.toDiagram s v h e
  rw [Period.clock] at H
  exact le_trans (mul_le_mul_of_nonneg_left
    (along_path D.meet w.low w.high y j l g.small w.in_zone h q p o) (sq_nonneg _)) H.ge

end Z8
end HH
