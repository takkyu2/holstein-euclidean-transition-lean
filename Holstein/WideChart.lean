module

public import Holstein.SheetOuter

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


structure Wide (d m : ℕ) [NeZero m] (t : ℝ) (D : Junction) (u : ℝ) : Prop extends
    Crossing d m t D u where
  two : 2 ≤ beta D.c m t
  motion : ∀ k : ℝ, |k| ≤ Δ →
      Osc.smallness (m+2*(d:ℝ)) t (field m t k) (beta D.c m t) ≤ 1/100
  left : ∀ k ∈ Atlas.area, k < tuned D m u →
    (∃ v ∈ zone (32*D.c), k = tuned D m v ∧ v < u) ∨ Atlas.Covers d m D.c t k false
  right : ∀ k ∈ Atlas.area, tuned D m u < k →
    (∃ v ∈ zone (32*D.c), k = tuned D m v ∧ u < v) ∨ Atlas.Covers d m D.c t k true

theorem wide (D : Junction) (hc : 1000000 ≤ D.c) (a : 2 ≤ d) (v : d ≤ 3)
    (r : D.r = Ratio d D.c D.x D.y D.s) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ u, Wide d m t D u := by
  filter_upwards [crossing D hc a v r,Atlas.split hc r false,Atlas.split hc r true]
    with m y f g _
  filter_upwards [y,f,g,low_cost d m D.positive] with t w i j h
  obtain ⟨u,q⟩ := w
  exact ⟨u,q,h.1,h.2,i u q.tilt,j u q.tilt⟩

theorem Wide.charge_order (w : Wide d m t D u) (h : k ∈ Atlas.area) (p : k < tuned D m u) :
    ChargeAt d m D.c t k := by
  rcases w.left k h p with ⟨v,g,rfl,l⟩|s
  · have j := selected_charge D w.large w.hop w.cold w.corner l w.low w.high
      w.ratio w.sharp w.toCrossing.in_zone g
    unfold ChargeAt
    filter_upwards [j] with n a x z
    exact ⟨staggered_limit (phase_shape n).1 w.cold x z,a x z⟩
  exact Sheet.outer_charge s w.low w.high w.hop w.cold

end Z8
end HH
