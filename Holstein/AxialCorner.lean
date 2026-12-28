module

public import Holstein.LeftCorner
public import Holstein.AxialWindow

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

theorem axial_window {d : ℕ} (a : 2 ≤ d) (b : d ≤ 3) {c : ℝ} (hc : 1000000 ≤ c) :
    ∃ H z v, H ∈ Set.Ioo (√(Δ^2-1)) (√(Δ^2-1)+4/c) ∧
      H < Δ-1/32 ∧ v = H/(Δ+1) ∧ z ∈ Set.Icc 0 (exp (-(c/32))) ∧
      v-z ∈ Set.Icc (4/5:ℝ) (9/10) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ),
        0 < t ∧ 2 ≤ beta c m t ∧ ∃ h ∈ Set.Ioo (√(Δ^2-1)) (Δ-1/32), |h-H| < η ∧
          CornerAt d m c t h z v ∧
          (∀ k ∈ Set.Ico (h-1/m) h, LeftOrder d m c t k) ∧
          (∀ k ∈ Set.Ioc h (h+1/m), ShortCharge d m c t k) := by
  obtain ⟨D,rfl,r⟩ := Junction.make d c hc
  obtain ⟨e,l⟩ := positions D hc
  have t := D.meet.q_bound
  unfold Macro.jump at t
  refine ⟨D.H,zc D.x D.y,D.s.1,D.meet.shift,D.meet.field.2,e,⟨D.meet.zc_bound.1,l⟩,
    ⟨by linarith only [t.1],by linarith only [t.2]⟩,fun η g => ?_⟩
  filter_upwards [crossing D hc a b r,field_near D g] with m y z _
  filter_upwards [y,low_cost d m D.meet.cpos] with k w q
  obtain ⟨u,p⟩ := w
  obtain ⟨j,o⟩ := z u p.tilt
  exact ⟨p.hop,q.1,tuned D m u,j,o,measures D hc p.cold p.corner,
    fun _ h => p.left j q.1 q.2 h,fun _ h => p.right h⟩

end Z8
end HH
