module

public import Holstein.ShardStrong
public import Holstein.ChartPoint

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

theorem large_gap (e : v ≠ u) :
    ∀ᶠ n in atTop, 1 ≤ (↑(phaseIndex n+3:ℕ):ℝ)*|v-u| := by
  have y := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp
    ((tendsto_add_atTop_nat 3).comp phase_large)
  exact (y.atTop_mul_const (abs_pos.mpr (sub_ne_zero.mpr e))).eventually (eventually_ge_atTop 1)

theorem Crossing.diagram (w : Crossing d m t D u)
    (e : v ≠ u) (g : v ∈ zone (32*D.c)) {N : ℕ} [NeZero N] (s : 2*m < N) :
    ∀ᶠ n in atTop, 1 ≤ (↑(phaseIndex n+3:ℕ):ℝ)*|v-u| ∧
      ∀ᶠ K in atTop, ∃ f : Gas.Activities d N (phaseIndex n+3),
        Rich D.c w.high (Gas.activities f) ∧ Period.Realized ⟨D,m,K,t⟩ f ∧
          Favor D.meet (Gas.remainder w.high (Gas.activities f)) u v := by
  filter_upwards [large_gap e,phase_large.eventually
    (section_floor D w.large w.hop w.cold w.corner e)] with n l y
  refine ⟨l,?_⟩
  filter_upwards [w.sharp,y] with K t₀ f₀
  obtain ⟨ε,k⟩ := t₀
  obtain ⟨z,x⟩ := Shard.richer (N:=N) w.high (phase_shape n).1 (phase_shape n).2
    ⟨D,m,K,t⟩ w.low w.large w.hop k
  refine ⟨_,z,x,?_⟩
  rw [realize_cost D _ K s w.high w.ratio w.hop z.toDiagram x g,
    realize_cost D _ K s w.high w.ratio w.hop z.toDiagram x w.in_zone,
    add_sub_add_right_eq_sub] at f₀
  exact f₀

end Z8
end HH
