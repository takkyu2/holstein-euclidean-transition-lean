module

public import Holstein.AxialDecay
public import Holstein.CrossDiagram
public import Holstein.SpanDistance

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


def ShortCharge (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∀ᶠ n in atTop, ∀ i j : Box d (phaseIndex n+3),
    Tendsto (charged m t (beta c m t) (field m t k) i j) atTop
      (𝓝 (staggered m t (beta c m t) (field m t k) i j)) ∧
    (i ≠ j → |staggered m t (beta c m t) (field m t k) i j| ≤
      3 * exp (-(sep i j:ℝ)/4))

theorem Crossing.charge_fall (w : Crossing d m t D u) (p : u < v)
    (h : v ∈ zone (32*D.c)) : ShortCharge d m D.c t (tuned D m v) := by
  filter_upwards [w.diagram p.ne' h (N:=2*m+1) (by omega)] with n y i j
  have z := (phase_shape n).1
  have G := staggered_limit (t:=t) (m:=m) (μ:=field m t (tuned D m v)) z w.cold i j
  refine ⟨G,fun e => le_of_tendsto G.abs ?_⟩
  filter_upwards [y.2] with K F
  obtain ⟨f,a,s,q⟩ := F
  let R : Run := ⟨D,m,K,t⟩
  have : NeZero R.m := inferInstanceAs (NeZero m)
  have r := Period.charge_decay R (show 2*m < 2*m+1 by omega) w.ratio z w.hop
    a s w.in_zone h p y.1 w.low w.large q (slow_sep z j) e
  rw [Period.clock] at r
  exact r.trans (fade_sep i j)

theorem Crossing.right (w : Crossing d m t D u)
    (p : k ∈ Set.Ioc (tuned D m u) (tuned D m u + 1/m)) : ShortCharge d m D.c t k := by
  have s : |k-tuned D m u| ≤ 1/m := abs_le.mpr
    ⟨by linarith [p.1,show 0 ≤ (1:ℝ)/m by positivity],by linarith [p.2]⟩
  obtain ⟨v,h,y,_,r⟩ := w.near s
  rw [y]
  exact w.charge_fall (r.mp p.1) h

end Z8
end HH
