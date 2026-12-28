module

public import Holstein.DirectPlane
public import Holstein.PlaneStatic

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

theorem direct_two :
    ∀ᶠ c : ℝ in atTop, ∃ H z v, H ∈ Set.Ioo (√(Δ^2-1)) (√(Δ^2-1)+4/c) ∧
      H < Δ-1/32 ∧ v = H/(Δ+1) ∧ z ∈ Set.Icc 0 (exp (-(c/32))) ∧
      v-z ∈ Set.Icc (4/5:ℝ) (9/10) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ),
        0 < t ∧ 2 ≤ beta c m t ∧ ∃ h ∈ Set.Ioo (√(Δ^2-1)) (Δ-1/32), |h-H| < η ∧
          CornerAt 2 m c t h z v ∧
          (∀ k ∈ Set.Ico 0 h, LeftOrder 2 m c t k ∧ Still 2 m c t k) ∧
          NoCondensate m t (beta c m t) ∧
          (∀ k ∈ Set.Ioc h (Δ-1/32), ShortCharge 2 m c t k ∧ Keel.Flowing 2 m c t k ∧
            PowerLaw m t (beta c m t) (field m t k) ∧
            Census m t (beta c m t) (field m t k) ∧ Static m t (beta c m t) (field m t k)) := by
  filter_upwards [direct_plane] with c y
  obtain ⟨H,z,v,i,g,l,u,w,o⟩ := y
  refine ⟨H,z,v,i,g,l,u,w,fun η j => ?_⟩
  filter_upwards [o η j] with m q _
  filter_upwards [q] with t d
  obtain ⟨r,b,h,e,p,c₁,f,a,B⟩ := d
  refine ⟨r,b,h,e,p,c₁,f,a,fun k s => ?_⟩
  obtain ⟨n,x,y,z⟩ := B k s
  exact ⟨n,x,y,z,static_rise z b⟩

end Z8
end HH
