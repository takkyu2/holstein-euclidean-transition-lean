module

public import Holstein.OppositePair
public import Holstein.CrossDiagram
public import Holstein.SpanDistance
public import Holstein.PairNorm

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

theorem small_quantum (D : Junction) : quantum D.s.2 ^ 2 * 3 ≤ 1 := by
  rw [quantum,div_pow,mul_pow]
  have k := pow_le_one₀ (exp_pos (-2)).le (exp_le_one_iff.mpr (by norm_num : (-2:ℝ) ≤ 0))
    (n:=2)
  have l := mul_le_mul k (intervals D.meet).2 (sq_nonneg _) zero_le_one
  linarith

theorem Crossing.exp_fall (w : Crossing d m t D u) (p : v < u)
    (h : v ∈ zone (32*D.c)) :
    ∀ᶠ n in atTop, ∀ i j : Box d (phaseIndex n+3),
    |pairing m t (beta D.c m t) (field m t (tuned D m v)) i j| ≤
      exp (-(sep i j:ℝ)/4) := by
  filter_upwards [w.diagram p.ne h (N:=2*(m+1)+1) (by omega)] with n y i j
  have z := (phase_shape n).1
  refine le_of_tendsto (pairing_limit z w.cold i j).abs ?_
  filter_upwards [y.2] with K F
  by_cases e : i=j
  · subst j
    rw [sep_self,Nat.cast_zero,neg_zero,zero_div,exp_zero]
    exact paired_norm ..
  obtain ⟨f,a,s,q⟩ := F
  let R : Run := ⟨D,m,K,t⟩
  have : NeZero R.m := inferInstanceAs (NeZero m)
  have r := Period.pair_decay R (show 2*(m+1) < 2*(m+1)+1 by omega) w.ratio z w.hop
    a s w.in_zone h p y.1 w.low w.large q (slow_sep z j) e
  rw [Period.clock] at r
  refine r.trans ((mul_le_mul_of_nonneg_left (fade_sep i j) (sq_nonneg _)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (exp_pos _).le (small_quantum D)

end Z8
end HH
