module

public import Holstein.PulseQuiet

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
open Period Product
variable {L : ℕ} [NeZero L]


def Still (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  Weak d m c t k ∧ Quiet d m c t k ∧ ∀ i : Fin d,
    Tendsto (fun n => cycle d m (phaseIndex n+3) c t k i) atTop (𝓝 0)

theorem cycle_eq (D : Junction) (h : 3 ≤ L) (b : 0 < beta D.c m t) (v : ℝ)
    (i : Fin d) : cycle d m L D.c t (tuned D m v) i =
    ratio m D.c t (tuned D m v) (straight L i) := by
  rw [ratio,straight_norm,cycle,pulse_scale D h b]
  have z : 0 < (L:ℝ) := by positivity
  field_simp

theorem Crossing.still (w : Crossing d m t D u)
    (p : k ∈ Set.Ico (tuned D m u - 1/m) (tuned D m u)) : Still d m D.c t k := by
  have s : |k-tuned D m u| ≤ 1/m := abs_le.mpr
    ⟨by linarith [p.1],by linarith [p.2,show 0 ≤ (1:ℝ)/m by positivity]⟩
  obtain ⟨v,h,y,l,_⟩ := w.near s
  rw [y]
  have a := w.weak (l.mp p.2) h
  refine ⟨a,a.quiet,fun i => ?_⟩
  have z := a.quiet (fun n => straight (phaseIndex n+3) i) (fun _ => 0) 1
    zero_lt_one tendsto_const_nhds (Eventually.of_forall fun n =>
      ⟨straight_flat i,by rw [straight_norm,one_mul]⟩)
  exact z.congr fun n => (cycle_eq D (phase_shape n).1 (zero_lt_one.trans_le w.cold) v i).symm

end Z8
end HH
