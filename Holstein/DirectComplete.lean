module

public import Holstein.DirectBoundary

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard
open Macro Tri Wall Wall.Model
variable {d m : ℕ} [NeZero m] {c t k u v q z : ℝ} {D : Junction}

theorem direct (d : ℕ) (a : 2 ≤ d) (b : d ≤ 3) : Direct d := by
  refine ⟨jump_error_zero,?_⟩
  filter_upwards [eventually_ge_atTop (1000000:ℝ),Keel.frost,
    eventually_ge_atTop (100000000 * Drum.feeMax^2)] with c hc fr r₀
  obtain ⟨D,rfl,r⟩ := Junction.make d c hc
  obtain ⟨e,l⟩ := positions D hc
  have t := D.meet.q_bound
  unfold Macro.jump at t
  refine ⟨D.H,zc D.x D.y,D.s.1,selected D hc,
    D.meet.shift,D.meet.field.2,e,⟨D.meet.zc_bound.1,l⟩,
    ⟨by linarith only [t.1],by linarith only [t.2]⟩,fun η g => ?_⟩
  filter_upwards [wide D hc a b r,field_near D g,Keel.precise D hc] with m y z hi _
  filter_upwards [y,hi] with k w sh
  obtain ⟨u,p⟩ := w
  obtain ⟨j,o⟩ := z u p.tilt
  have nonneg : 0 ≤ tuned D m u := (Real.sqrt_nonneg _).trans j.1.le
  have c₀ := measures D hc p.cold p.corner
  have left (x) (h : x ∈ Set.Ico 0 (tuned D m u)) : Checkerboard d m D.c k x := by
    have l : x ∈ Atlas.area := ⟨h.1,(h.2.trans j.2).le⟩
    have s := p.still l h.2
    have v := p.polarized l h.2
    have g := p.low_order l h.2
    have i := Lens.left p l h.2
    exact ⟨g,s,i,v,low_waves v s,bounded_pair (by omega) p.two g.2.2 i⟩
  have right (x) (h : x ∈ Set.Ioc (tuned D m u) (Δ-1/32)) : Coherent d m D.c k x :=
    p.coherent fr sh r₀ ⟨nonneg.trans h.1.le,h.2⟩ h.1
  exact ⟨p.hop,p.two,tuned D m u,j,o,c₀.pin p.cold D.meet.shift e ⟨D.meet.zc_bound.1,l⟩,
    Vacancy.doped p.hop p.cold c₀,left,right,fun μ => trace_control d m k μ p.two,
    unique_boundary a b ⟨nonneg,j.2.le⟩ left right,fun _ => uniform_plane _ p.two p.hop.le⟩

theorem strong_three : Direct 3 := direct 3 (by decide) le_rfl

theorem strong_two : Direct 2 := direct 2 le_rfl (by decide)

end Z8
end HH
