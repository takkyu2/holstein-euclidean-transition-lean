module

public import Holstein.TiltFloor

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard

open Macro Tri Wall Wall.Model
variable {d m : ℕ} [NeZero m] {c t k u v q z a b : ℝ}

theorem tilt_rise (D : Junction) (hc : 1000000 ≤ D.c) (ht : 0 < t) (hb : 1 ≤ beta D.c m t)
    (w : DensityStep d m D.c t (atTilt m D.c k t (Period.slope D) u) (zc D.x D.y) D.s.1)
    (e : v ≠ u) :
    max (v-u) 0 - 4*tolerance D.c*|v-u| <
      residual d m D.c k t (Period.slope D) (zc D.x D.y) v -
      residual d m D.c k t (Period.slope D) (zc D.x D.y) u := by
  obtain ⟨a,b,l,r,_,_,f,g,y,_⟩ := w
  have x := D.meet.q_bound
  have p : 0 < Period.slope D := D.meet.jump_pos
  have j : Period.slope D = 2*(D.s.1 - zc D.x D.y) := rfl
  change _ ≤ Period.slope D ∧ Period.slope D ≤ _ at x
  have q := allowed hc
  have z := mul_lt_mul_of_pos_right (show 1 < Period.slope D by linarith [x.1]) q.1
  have t' := mul_le_mul_of_nonneg_right (show Period.slope D ≤ 2 by linarith [x.2]) q.1.le
  obtain ⟨f₁,f₂⟩ := abs_le.mp f
  obtain ⟨g₁,g₂⟩ := abs_le.mp g
  rcases lt_or_gt_of_ne e with h|h
  · have i : zc D.x D.y + 2 * Period.slope D * tolerance D.c ∈ Set.Ioo a b :=
      ⟨by linarith only [f₂,z],by linarith only [f₁,t',y,q.2]⟩
    refine lt_of_le_of_lt (le_of_eq ?_) (tilt_support ht D.meet.cpos p hb l r i e _)
    rw [max_eq_right (sub_nonpos.mpr h.le),abs_of_neg (sub_neg.mpr h)]
    field_simp
    ring
  have i : D.s.1 - 2 * Period.slope D * tolerance D.c ∈ Set.Ioo a b :=
    ⟨by linarith only [g₂,t',y,q.2],by linarith only [g₁,z]⟩
  refine lt_of_le_of_lt (le_of_eq ?_) (tilt_support ht D.meet.cpos p hb l r i e _)
  rw [max_eq_left (sub_nonneg.mpr h.le),abs_of_pos (sub_pos.mpr h)]
  have j' : D.s.1 - 2 * Period.slope D * tolerance D.c - zc D.x D.y =
      Period.slope D * (1/2-2*tolerance D.c) := by rw [j];ring
  rw [j']
  field_simp
  ring

end Z8
end HH
