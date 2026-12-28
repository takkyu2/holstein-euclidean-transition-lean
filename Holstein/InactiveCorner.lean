module

public import Holstein.AlignedCorner
public import Holstein.PulseCycle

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

theorem inactive_corner {d : ℕ} (a : 2 ≤ d) (b : d ≤ 3) {e : ℝ} (he : 0 < e) :
    ∀ᶠ c : ℝ in atTop, ∃ H z v A, (exp (-2)/6)^2 ≤ A ∧ H ∈ Set.Ioo (√(Δ^2-1)) (√(Δ^2-1)+4/c) ∧
      H < Δ-1/32 ∧ v = H/(Δ+1) ∧ z ∈ Set.Icc 0 (exp (-(c/32))) ∧
      v-z ∈ Set.Icc (4/5:ℝ) (9/10) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ),
        0 < t ∧ 2 ≤ beta c m t ∧ ∃ h ∈ Set.Ioo (√(Δ^2-1)) (Δ-1/32), |h-H| < η ∧
          CornerAt d m c t h z v ∧
          (∀ k ∈ Set.Ico (h-1/m) h, LeftOrder d m c t k ∧ Still d m c t k) ∧
          (∀ k ∈ Set.Ioc h (h+1/m), ShortCharge d m c t k ∧ PairRise d m c t k e A) ∧
          (d = 2 → NoCondensate m t (beta c m t)) := by
  obtain ⟨B,y,f,j⟩ := achieve he
  have : NeZero B := ⟨y.ne'⟩
  filter_upwards [j] with c j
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
  filter_upwards [crossing D hc a b r,field_near D g] with m y z _
  filter_upwards [y,low_cost d m D.meet.cpos] with k w q
  obtain ⟨u,p⟩ := w
  obtain ⟨j',o⟩ := z u p.tilt
  refine ⟨p.hop,q.1,tuned D m u,j',o,measures D hc p.cold p.corner,
    fun _ h => ⟨p.left j' q.1 q.2 h,p.still h⟩,fun k h => ⟨p.right h,?_⟩,
    fun _ => no_condensation _ p.cold p.hop.le⟩
  have s : |k-tuned D m u| ≤ 1/m := abs_le.mpr
    ⟨by linarith [h.1,show 0 ≤ (1:ℝ)/m by positivity],by linarith [h.2]⟩
  obtain ⟨v,g,rfl,_,r⟩ := p.near s
  exact p.pair_rise (r.mp h.1) g he j f

end Z8
end HH
