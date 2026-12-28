module

public import Holstein.Pulse
public import Holstein.WardLattice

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
open Period Product
variable {L : ℕ} [NeZero L]


def Weak (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ (F : Roads d (phaseIndex n+3) → ℝ) (r : ℝ),
    Ward.Flat F r → |pulse m c t k F| ≤ A * (r+Ward.toll (phaseIndex n+3)) *
      (↑(phaseIndex n+3:ℕ):ℝ)^d

theorem Crossing.weak (w : Crossing d m t D u)
    (y : v < u) (g : v ∈ zone (32*D.c)) : Weak d m D.c t (tuned D m v) := by
  have b : 0 < beta D.c m t := lt_of_lt_of_le zero_lt_one w.cold
  refine ⟨Ward.amp d (Ward.peak D) / beta D.c m t,?_,?_⟩
  · unfold Ward.amp Ward.capacity
    have := Ward.peak_nn D
    positivity
  filter_upwards [w.needle y.ne g (N:=2*m+1) (by omega)] with n p F l f
  obtain ⟨h,e⟩ := phase_shape n
  refine le_of_tendsto (pulse_limit D h b v F).abs ?_
  filter_upwards [p.2] with K q
  obtain ⟨⟨ε,z⟩,i,_,a⟩ := q
  let S : Run := ⟨D,m,K,t⟩
  have : NeZero S.m := inferInstanceAs (NeZero m)
  have j := Ward.low_curve S v w.high i g h w.low w.hop w.ratio (by dsimp [S];omega)
    e w.large z y w.in_zone a p.1 (by unfold phaseIndex;omega) f
  rw [abs_div,abs_of_pos b,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right j b.le

end Z8
end HH
