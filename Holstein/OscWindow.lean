module

public import Holstein.OscCold
public import Holstein.ChargeMotion
public import Holstein.ChargeWindow

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard

open Macro Tri Wall Wall.Model
variable {d m : ℕ} [NeZero m] {c t k u v q z a b : ℝ}

def LatticeAt (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∀ᶠ n in atTop,
    Tendsto (Osc.motion (wire d m (phaseIndex n+3)) t (beta c m t) (field m t k)) atTop
      (𝓝 (Osc.displacement (wire d m (phaseIndex n+3)) t (beta c m t) (field m t k))) ∧
    2/5 ≤ Osc.displacement (wire d m (phaseIndex n+3)) t (beta c m t) (field m t k)

theorem lattice_window {d : ℕ} (a : 2 ≤ d) (b : d ≤ 3) {c : ℝ} (hc : 1000000 ≤ c) :
    ∃ H z v, H ∈ Set.Ioo (√(Δ^2-1)) (√(Δ^2-1)+4/c) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ),
        0 < t ∧ 2 ≤ beta c m t ∧ ∃ h ∈ Set.Ioo (√(Δ^2-1)) (Δ-1/32), |h-H| < η ∧
          CornerAt d m c t h z v ∧ ∀ k ∈ Set.Ico (h-1/m) h, ChargeAt d m c t k ∧
            LatticeAt d m c t k := by
  obtain ⟨H,z,v,i,w⟩ := charge_window a b hc
  refine ⟨H,z,v,i,fun η e => ?_⟩
  filter_upwards [w η e] with m l _
  filter_upwards [l,low_cost d m (show 0 < c by linarith)] with t p q
  obtain ⟨ht,_,h,g,u,j,r⟩ := p
  refine ⟨ht,q.1,h,g,u,j,fun k b => ⟨r k b,?_⟩⟩
  unfold LatticeAt
  filter_upwards [r k b] with n f
  exact ⟨Osc.motion_limit (budget d m (phase_shape n).1) q.1 _ _,
    mode_floor (phase_shape n).1 q.1 (q.2 k (left_range g b)) (fun x y => (f x y).2)⟩

end Z8
end HH
