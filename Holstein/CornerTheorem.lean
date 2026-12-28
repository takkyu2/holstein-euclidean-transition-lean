module

public import Holstein.CornerRead
public import Holstein.CornerField

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard

open Macro

theorem passage {d : ℕ} (a : 2 ≤ d) (v : d ≤ 3) (D : Junction)
    (r : D.r = Ratio d D.c D.x D.y D.s) (c : 1000000 ≤ D.c) :
    LargeJump d D.c := by
  have p := positions D c
  have t := D.meet.q_bound
  unfold Macro.jump at t
  refine ⟨D.H,zc D.x D.y,D.s.1,D.meet.shift,D.meet.field.2,p.1,⟨D.meet.zc_bound.1,p.2⟩,
    ⟨by linarith only [t.1],by linarith only [t.2]⟩,?_⟩
  intro η e
  filter_upwards [Z8.step D c a v r,field_near D e] with m w y inst
  filter_upwards [w] with k h
  obtain ⟨i,b,u,j,f⟩ := h
  exact ⟨i,b,_,(y u j).1,(y u j).2,measures D c b f⟩

/-- The quantitative pressure corner on the physical all-equal graph. -/
theorem large_jump (d : ℕ) (hd : 2 ≤ d) (v : d ≤ 3) (c : ℝ) (hc : 1000000 ≤ c) :
    LargeJump d c := by
  obtain ⟨D,rfl,r⟩ := Junction.make d c hc
  exact passage hd v D r hc

end Z8
end HH
