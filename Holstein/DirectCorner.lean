module

public import Holstein.UnionOrder
public import Holstein.KeelCycle
public import Holstein.InactiveCorner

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

theorem direct_corner {d : ℕ} (a : 2 ≤ d) (b : d ≤ 3) {e : ℝ} (he : 0 < e) :
    ∀ᶠ c : ℝ in atTop, ∃ H z v A, (exp (-2)/6)^2 ≤ A ∧ H ∈ Set.Ioo (√(Δ^2-1)) (√(Δ^2-1)+4/c) ∧
      H < Δ-1/32 ∧ v = H/(Δ+1) ∧ z ∈ Set.Icc 0 (exp (-(c/32))) ∧
      v-z ∈ Set.Icc (4/5:ℝ) (9/10) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ),
        0 < t ∧ 2 ≤ beta c m t ∧ ∃ h ∈ Set.Ioo (√(Δ^2-1)) (Δ-1/32), |h-H| < η ∧
          CornerAt d m c t h z v ∧
          (∀ k ∈ Set.Ico 0 h, LeftOrder d m c t k ∧ Still d m c t k) ∧
          (∀ k ∈ Set.Ioc h (Δ-1/32), ShortCharge d m c t k ∧
            Keel.High d m c t k ∧ Keel.Flowing d m c t k) ∧
          (∀ k ∈ Set.Ioc h (h+1/m), PairRise d m c t k e A) ∧
          (d = 2 → NoCondensate m t (beta c m t)) := by
  obtain ⟨B,y,f,j⟩ := achieve he
  have : NeZero B := ⟨y.ne'⟩
  filter_upwards [j,Keel.frost] with c j fr
  have hc := j.1
  obtain ⟨D,rfl,r⟩ := Junction.make d c hc
  obtain ⟨e,l⟩ := positions D hc
  have t := D.meet.q_bound
  unfold Macro.jump at t
  have q : exp (-2)/6 ≤ quantum D.s.2 := by
    rw [quantum]
    linarith only [mul_lt_mul_of_pos_left D.meet.r_bound (exp_pos (-2))]
  refine ⟨D.H,zc D.x D.y,D.s.1,quantum D.s.2 ^ 2,pow_le_pow_left₀ (by positivity) q _,
    D.meet.shift,D.meet.field.2,e,⟨D.meet.zc_bound.1,l⟩,
    ⟨by linarith only [t.1],by linarith only [t.2]⟩,fun η g => ?_⟩
  filter_upwards [wide D hc a b r,field_near D g,Keel.precise D hc] with m y z hi _
  filter_upwards [y,hi] with k w sh
  obtain ⟨u,p⟩ := w
  obtain ⟨j',o⟩ := z u p.tilt
  have nonneg : 0 ≤ tuned D m u := (Real.sqrt_nonneg _).trans j'.1.le
  refine ⟨p.hop,p.two,tuned D m u,j',o,measures D hc p.cold p.corner,
    fun _ h => ⟨p.low_order ⟨h.1,(h.2.trans j'.2).le⟩ h.2,p.still ⟨h.1,(h.2.trans j'.2).le⟩ h.2⟩,
    fun k h => ?_,fun k h => ?_,
    fun _ => no_condensation _ p.cold p.hop.le⟩
  · have l : k ∈ Atlas.area := ⟨nonneg.trans h.1.le,h.2⟩
    have t := Keel.high p fr sh l h.1
    exact ⟨p.high_order l h.1,t,t.flowing D rfl⟩
  have s : |k-tuned D m u| ≤ 1/m := abs_le.mpr
    ⟨by linarith [h.1,show 0 ≤ (1:ℝ)/m by positivity],by linarith [h.2]⟩
  obtain ⟨v,g,rfl,_,r⟩ := p.toCrossing.near s
  exact p.toCrossing.pair_rise (r.mp h.1) g he j f

end Z8
end HH
