module

public import Holstein.DirectCorner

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

theorem direct_three :
    ∀ᶠ c : ℝ in atTop, ∃ H z v, H ∈ Set.Ioo (√(Δ^2-1)) (√(Δ^2-1)+4/c) ∧
      H < Δ-1/32 ∧ v = H/(Δ+1) ∧ z ∈ Set.Icc 0 (exp (-(c/32))) ∧
      v-z ∈ Set.Icc (4/5:ℝ) (9/10) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ),
        0 < t ∧ 2 ≤ beta c m t ∧ ∃ h ∈ Set.Ioo (√(Δ^2-1)) (Δ-1/32), |h-H| < η ∧
          CornerAt 3 m c t h z v ∧
          (∀ k ∈ Set.Ico 0 h, LeftOrder 3 m c t k ∧ Still 3 m c t k) ∧
          (∀ k ∈ Set.Ioc h (Δ-1/32), ShortCharge 3 m c t k ∧
            Keel.Flowing 3 m c t k ∧ Keel.LongPair m c t k ∧ Extensive m c t k) := by
  filter_upwards [direct_corner (d:=3) (by decide) (by decide) zero_lt_one] with c r
  obtain ⟨H,z,v,_,_,j,p,y,e,l,w⟩ := r
  refine ⟨H,z,v,j,p,y,e,l,fun η g => ?_⟩
  filter_upwards [w η g] with m a _
  filter_upwards [a] with t q
  obtain ⟨b,f,h,d,i,u,L,R,_⟩ := q
  refine ⟨b,f,h,d,i,u,L,fun k s => ?_⟩
  obtain ⟨x,r,y⟩ := R k s
  exact ⟨x,y,r.long_pair,extensive r.2.1 r.long_pair⟩

end Z8
end HH
