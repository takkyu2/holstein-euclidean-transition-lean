module

public import Holstein.CornerLaw
public import Holstein.PhysicalCenter

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard

open Macro
variable {d m : ℕ} [NeZero m] {c t u x y : ℝ}

theorem maxwell (h : 1 ≤ beta c m t)
    (l : HasDerivWithinAt (bulk d m t (beta c m t)) x (Set.Iio u) u)
    (r : HasDerivWithinAt (bulk d m t (beta c m t)) y (Set.Ioi u) u)
    {p : ℝ} (z : p ∈ Set.Ioo (1+x) (1+y)) {w : ℝ} (e : w ≠ u) :
    bulk d m t (beta c m t) u - (p-1)*u < bulk d m t (beta c m t) w - (p-1)*w := by
  have g := convex d m h t
  rcases lt_or_gt_of_ne e with a|a
  · have j := g.slope_le_of_hasDerivWithinAt_Iio (Set.mem_univ _) (Set.mem_univ _) a l
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr a)] at j
    linarith only [j,mul_lt_mul_of_pos_right (show x < p-1 by linarith [z.1]) (sub_pos.mpr a)]
  have j := g.le_slope_of_hasDerivWithinAt_Ioi (Set.mem_univ _) (Set.mem_univ _) a r
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr a)] at j
  linarith only [j,mul_lt_mul_of_pos_right (show p-1 < y by linarith [z.2]) (sub_pos.mpr a)]

theorem quant (D : Junction) (hc : 1000000 ≤ D.c)
    (n : 0 ≤ x) (a : |x-zc D.x D.y| ≤ 2*Tri.tolerance D.c)
    (b : |y-D.s.1| ≤ 2*Tri.tolerance D.c) (s : 799/1000 ≤ y-x) :
    Gap D.c (zc D.x D.y) D.s.1 (1+x) (1+y) := by
  have e := Tri.allowed hc
  have h := D.meet.q_bound
  have z := D.meet.zc_bound
  unfold jump at h
  have p : Tri.tolerance D.c = exp (-(D.c/20)) := by unfold Tri.tolerance;ring_nf
  rw [Gap,← p]
  obtain ⟨i,j⟩ := abs_le.mp a
  obtain ⟨l,r⟩ := abs_le.mp b
  have w : 4/5 ≤ D.s.1-zc D.x D.y := by linarith only [h.1]
  have k := mul_le_mul_of_nonneg_left w e.1.le
  refine ⟨by linarith only [n],by linarith only [j,z.2,e.2],by linarith only [l,w,z.1,e.2],
    by linarith only [r,h.2,z.2,e.2],by simpa using a,by simpa using b,
    by linarith only [l,j,k],by linarith only [s]⟩

end Z8
end HH
