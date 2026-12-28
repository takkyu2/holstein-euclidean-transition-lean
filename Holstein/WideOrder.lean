module

public import Holstein.WideChart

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


theorem Wide.low_order (w : Wide d m t D u) (h : k ∈ Atlas.area)
    (p : k < tuned D m u) : LeftOrder d m D.c t k := by
  have j := w.charge_order h p
  refine ⟨j,?_,?_⟩
  · unfold LatticeAt
    filter_upwards [j] with n f
    exact ⟨Osc.motion_limit (budget d m (phase_shape n).1) w.two _ _,
      mode_floor (phase_shape n).1 w.two (w.motion k (Atlas.room h).le) (fun x y => (f x y).2)⟩
  rcases w.left k h p with ⟨v,g,rfl,l⟩|s
  · unfold ShortPair
    filter_upwards [w.toCrossing.exp_fall l g] with n z i j
    exact ⟨pairing_limit (phase_shape n).1 w.cold i j,z i j⟩
  exact Sheet.outer_pair s w.low w.high w.hop w.cold

theorem Wide.high_order (w : Wide d m t D u) (h : k ∈ Atlas.area)
    (p : tuned D m u < k) : ShortCharge d m D.c t k := by
  rcases w.right k h p with ⟨v,g,rfl,l⟩|s
  · exact w.toCrossing.charge_fall l g
  exact Sheet.outer_stagger s w.low w.high w.hop w.cold

end Z8
end HH
