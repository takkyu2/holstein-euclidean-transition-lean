module

public import Holstein.DirectCorner
public import Holstein.PlaneCensus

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

theorem direct_plane :
    ∀ᶠ c : ℝ in atTop, ∃ H z v, H ∈ Set.Ioo (√(Δ^2-1)) (√(Δ^2-1)+4/c) ∧
      H < Δ-1/32 ∧ v = H/(Δ+1) ∧ z ∈ Set.Icc 0 (exp (-(c/32))) ∧
      v-z ∈ Set.Icc (4/5:ℝ) (9/10) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ),
        0 < t ∧ 2 ≤ beta c m t ∧ ∃ h ∈ Set.Ioo (√(Δ^2-1)) (Δ-1/32), |h-H| < η ∧
          CornerAt 2 m c t h z v ∧
          (∀ k ∈ Set.Ico 0 h, LeftOrder 2 m c t k ∧ Still 2 m c t k) ∧
          NoCondensate m t (beta c m t) ∧
          (∀ k ∈ Set.Ioc h (Δ-1/32), ShortCharge 2 m c t k ∧ Keel.Flowing 2 m c t k ∧
            PowerLaw m t (beta c m t) (field m t k) ∧ Census m t (beta c m t) (field m t k)) := by
  filter_upwards [eventually_ge_atTop (1000000:ℝ),Keel.frost,
    eventually_ge_atTop (100000000 * Drum.feeMax^2)] with c hc fr r₀
  obtain ⟨D,rfl,r⟩ := Junction.make 2 c hc
  obtain ⟨e,l⟩ := positions D hc
  have t := D.meet.q_bound
  unfold Macro.jump at t
  refine ⟨D.H,zc D.x D.y,D.s.1,
    D.meet.shift,D.meet.field.2,e,⟨D.meet.zc_bound.1,l⟩,
    ⟨by linarith only [t.1],by linarith only [t.2]⟩,fun η g => ?_⟩
  filter_upwards [wide D hc (d:=2) le_rfl (by decide) r,field_near D g,Keel.precise D hc] with m y z hi _
  filter_upwards [y,hi] with k w sh
  obtain ⟨u,p⟩ := w
  obtain ⟨j',o⟩ := z u p.tilt
  have nonneg : 0 ≤ tuned D m u := (Real.sqrt_nonneg _).trans j'.1.le
  refine ⟨p.hop,p.two,tuned D m u,j',o,measures D hc p.cold p.corner,
    fun _ h => ⟨p.low_order ⟨h.1,(h.2.trans j'.2).le⟩ h.2,p.still ⟨h.1,(h.2.trans j'.2).le⟩ h.2⟩,
    no_condensation _ p.cold p.hop.le,fun k h => ?_⟩
  have l : k ∈ Atlas.area := ⟨nonneg.trans h.1.le,h.2⟩
  have t := Keel.high p fr sh l h.1
  have q := Drum.lower_pair p fr sh r₀ l h.1
  exact ⟨p.high_order l h.1,t.flowing D rfl,power_law q p.hop p.cold,census q p.cold⟩

end Z8
end HH
