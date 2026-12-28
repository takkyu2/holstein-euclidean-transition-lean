module

public import Holstein.SheetCurve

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


theorem relocate (D : Junction) (m : ℕ) [NeZero m] (k : ℝ) : k = tuned D m (Atlas.mark D m k) := by
  change k = D.h m + Atlas.mark D m k / Atlas.scale D m
  rw [Atlas.mark,mul_div_cancel_right₀ _ (Atlas.gt D m).ne'];ring

theorem Wide.outer_weak (w : Wide d m t D u) (s : Atlas.Covers d m D.c t k false) :
    Weak d m D.c t k := by
  obtain ⟨o,R,v,c,h,y,g⟩ := s
  let f := Atlas.mark D m k
  have r : tuned D m f = R.h m + v / Atlas.scale R m := (relocate D m k).symm.trans g
  have b : 0 < beta D.c m t := zero_lt_one.trans_le w.cold
  refine ⟨Ward.amp d (16 * Needle.overhead R 4) / beta D.c m t,?_,?_⟩
  · unfold Ward.amp Ward.capacity Needle.overhead
    positivity
  refine Eventually.of_forall fun n F l a => ?_
  rw [relocate D m k]
  refine le_of_tendsto (pulse_limit D (phase_shape n).1 b f F).abs ?_
  filter_upwards [y] with K z
  have p : Sheet.Panel d (2*(m+1)+1) (phaseIndex n+3) false ⟨R,m,K,t⟩ v :=
    ⟨w.low,w.high,(phase_shape n).1,(phase_shape n).2,by simp,w.hop,h,z.1⟩
  have j := Sheet.norm p c r (by unfold phaseIndex;omega) a
  rw [abs_div,abs_of_pos b,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right j b.le

theorem Wide.still (w : Wide d m t D u) (h : k ∈ Atlas.area)
    (p : k < tuned D m u) : Still d m D.c t k := by
  have a : Weak d m D.c t k := by
    rcases w.left k h p with ⟨v,g,rfl,l⟩|s
    · exact w.toCrossing.weak l g
    exact w.outer_weak s
  refine ⟨a,a.quiet,fun i => ?_⟩
  rw [relocate D m k] at a ⊢
  have z := a.quiet (fun n => straight (phaseIndex n+3) i) (fun _ => 0) 1
    zero_lt_one tendsto_const_nhds (Eventually.of_forall fun n =>
      ⟨straight_flat i,by rw [straight_norm,one_mul]⟩)
  exact z.congr fun n => (cycle_eq D (phase_shape n).1 (zero_lt_one.trans_le w.cold) _ i).symm

end Z8
end HH
