module

public import Holstein.PairLow
public import Holstein.OscWindow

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

def ShortPair (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∀ᶠ n in atTop, ∀ i j : Box d (phaseIndex n+3),
    Tendsto (paired m t (beta c m t) (field m t k) i j) atTop
      (𝓝 (pairing m t (beta c m t) (field m t k) i j)) ∧
    |pairing m t (beta c m t) (field m t k) i j| ≤ exp (-(sep i j:ℝ)/4)

def LeftOrder (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ChargeAt d m c t k ∧ LatticeAt d m c t k ∧ ShortPair d m c t k

theorem Crossing.pair (w : Crossing d m t D u)
    (p : k ∈ Set.Ico (tuned D m u - 1/m) (tuned D m u)) : ShortPair d m D.c t k := by
  have s : |k-tuned D m u| ≤ 1/m := abs_le.mpr
    ⟨by linarith [p.1],by linarith [p.2,show 0 ≤ (1:ℝ)/m by positivity]⟩
  obtain ⟨v,h,y,l,_⟩ := w.near s
  unfold ShortPair
  rw [y]
  filter_upwards [w.exp_fall (l.mp p.2) h] with n z i j
  exact ⟨pairing_limit (phase_shape n).1 w.cold i j,z i j⟩

theorem Crossing.left (w : Crossing d m t D u)
    (z : tuned D m u ∈ Set.Ioo (√(Δ^2-1)) (Δ-1/32)) (b : 2 ≤ beta D.c m t)
    (s : ∀ k : ℝ, |k| ≤ Δ →
      Osc.smallness (m+2*(d:ℝ)) t (field m t k) (beta D.c m t) ≤ 1/100)
    (p : k ∈ Set.Ico (tuned D m u - 1/m) (tuned D m u)) : LeftOrder d m D.c t k := by
  refine ⟨w.charge p,?_,w.pair p⟩
  unfold LatticeAt
  filter_upwards [w.charge p] with n f
  exact ⟨Osc.motion_limit (budget d m (phase_shape n).1) b _ _,
    mode_floor (phase_shape n).1 b (s k (left_range z p)) (fun x y => (f x y).2)⟩

end Z8
end HH
