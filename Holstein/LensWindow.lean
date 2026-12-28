module

public import Holstein.LensLimit
public import Holstein.CrossDiagram

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
open Z8 Wall.Model
variable {d N L m : ℕ} [NeZero L] [NeZero m] {ρ₀ : Option Bool} {a : Bool}
    {c t β μ k u v : ℝ} {D : Junction}
    {M : Op (Site (Index d m L))}

theorem interior (w : Crossing d m t D u) (e : v ≠ u) (f : a = true ↔ 0 < v-u)
    (g : v ∈ zone (32*D.c)) :
    Tracked d m a D.c t (tuned D m v) := by
  let N := 2*(m+1)+1
  have s : 2*m < N := by unfold N;omega
  unfold Tracked
  filter_upwards [large_gap e,phase_large.eventually
    (section_floor D w.large w.hop w.cold w.corner e)] with n l y M j
  refine remove (v:=v) D ?_ j
  filter_upwards [w.sharp,y] with K t₀ f₀
  let R : Run := ⟨D,m,K,t⟩
  have p : Seed d N (phaseIndex n+3) R v :=
    ⟨w.low,w.high,(phase_shape n).1,(phase_shape n).2,by dsimp [R,N];omega,
      w.hop,w.large,t₀,g⟩
  obtain ⟨ε,k⟩ := t₀
  obtain ⟨z,x⟩ := Shard.richer (N:=N) w.high (phase_shape n).1 (phase_shape n).2
    ⟨D,m,K,t⟩ w.low w.large w.hop k
  rw [realize_cost D _ K s w.high w.ratio w.hop z.toDiagram x g,
    realize_cost D _ K s w.high w.ratio w.hop z.toDiagram x w.in_zone,
    add_sub_add_right_eq_sub] at f₀
  have c : D.s.2 ≤ 1 := by nlinarith only [(intervals D.meet).2]
  exact ⟨_,_,central p w.ratio z f w.in_zone c l f₀⟩

theorem left (w : Wide d m t D u) (g : k ∈ Atlas.area) (h : k < tuned D m u) :
    Tracked d m false D.c t k := by
  rcases w.left k g h with ⟨v,q,rfl,l⟩|r
  · exact interior w.toCrossing l.ne (by simp [not_lt.mpr (sub_nonpos.mpr l.le)]) q
  exact exterior r w.low w.high w.hop

theorem right (w : Wide d m t D u) (g : k ∈ Atlas.area) (h : tuned D m u < k) :
    Tracked d m true D.c t k := by
  rcases w.right k g h with ⟨v,q,rfl,l⟩|r
  · exact interior w.toCrossing l.ne' (by simp [sub_pos.mpr l]) q
  exact exterior r w.low w.high w.hop

end Lens
end HH
