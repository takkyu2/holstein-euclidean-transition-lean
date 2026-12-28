module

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

def ChargeAt (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∀ᶠ n in atTop, ∀ x y : Box d (phaseIndex n+3),
    Tendsto (charged m t (beta c m t) (field m t k) x y) atTop
      (𝓝 (staggered m t (beta c m t) (field m t k) x y)) ∧
    6/25 ≤ staggered m t (beta c m t) (field m t k) x y

theorem Crossing.charge {D : Junction} (w : Crossing d m t D u)
    (p : k ∈ Set.Ico (tuned D m u - 1/m) (tuned D m u)) : ChargeAt d m D.c t k := by
  have s : |k-tuned D m u| ≤ 1/m := abs_le.mpr
    ⟨by linarith [p.1],by linarith [p.2,show 0 ≤ (1:ℝ)/m by positivity]⟩
  obtain ⟨v,h,y,l,_⟩ := w.near s
  have j := selected_charge D w.large w.hop w.cold w.corner (l.mp p.2) w.low w.high
    w.ratio w.sharp w.in_zone h
  unfold ChargeAt
  rw [y]
  filter_upwards [j] with n a x z
  exact ⟨staggered_limit (phase_shape n).1 w.cold x z,a x z⟩

theorem charge_window {d : ℕ} (a : 2 ≤ d) (b : d ≤ 3) {c : ℝ} (hc : 1000000 ≤ c) :
    ∃ H z v, H ∈ Set.Ioo (√(Δ^2-1)) (√(Δ^2-1)+4/c) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ),
        0 < t ∧ 1 ≤ beta c m t ∧ ∃ h ∈ Set.Ioo (√(Δ^2-1)) (Δ-1/32), |h-H| < η ∧
          CornerAt d m c t h z v ∧ ∀ k ∈ Set.Ico (h-1/m) h, ChargeAt d m c t k := by
  obtain ⟨D,rfl,r⟩ := Junction.make d c hc
  refine ⟨D.H,zc D.x D.y,D.s.1,D.meet.shift,fun η e => ?_⟩
  filter_upwards [crossing D hc a b r,field_near D e] with m y z _
  filter_upwards [y] with t w
  obtain ⟨u,p⟩ := w
  exact ⟨p.hop,p.cold,tuned D m u,(z u p.tilt).1,(z u p.tilt).2,
    measures D hc p.cold p.corner,fun _ l => p.charge l⟩

end Z8
end HH
