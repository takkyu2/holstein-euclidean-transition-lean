module

public import Holstein.Inverse

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace HH
namespace Cell


variable {a b c s : ℝ}

/-- A strict trapezoid bound. Its integrand is the derivative of sqRoot. -/
theorem trapezoid (hb : 4 < b) (hab : b < a) :
    0 < (a-b) * (tangent a + tangent b) - 2 * (sqRoot a - sqRoot b) := by
  let g := fun t => (t-b) * (tangent t + tangent b) - 2 * (sqRoot t - sqRoot b)
  let gp := fun t => (t-b) * curv (root t) - (tangent t - tangent b)
  have dg (t : ℝ) (ht : 4 < t) : HasDerivAt g (gp t) t := by
    convert (((hasDerivAt_id' t).sub_const b).mul ((dtangent ht).add_const (tangent b))).sub
      (((dsqRoot ht).sub_const (sqRoot b)).const_mul 2) using 1
    simp only [gp]
    ring
  obtain ⟨x,hx,ex⟩ := exists_hasDerivAt_eq_slope g gp hab
    (fun t ht => (dg t (hb.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => dg t (hb.trans ht.1))
  obtain ⟨z,hz,ez⟩ := exists_hasDerivAt_eq_slope tangent (fun t => curv (root t)) hx.1
    (fun t ht => (dtangent (hb.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun _ ht => dtangent (hb.trans ht.1))
  have u : curv (root z) < curv (root x) :=
    curv_inc (hb.trans hz.1) (hb.trans hx.1) hz.2
  rw [ez,div_lt_iff₀ (sub_pos.mpr hx.1)] at u
  have p : 0 < gp x := by unfold gp; linarith
  rw [ex] at p
  have gb : g b = 0 := by simp [g]
  rw [gb,sub_zero] at p
  exact (div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp p

/-- Intercept of the chord between a = c*s and b = c/s, divided by -c². -/
def intercept (c s : ℝ) :=
  ((c/s) * sqRoot (c*s) - c*s * sqRoot (c/s)) / (c*s-c/s) / c^2

theorem left_lt_right (hc : 0 < c) (hs : 1 < s) : c / s < c * s := by
  exact lt_trans (div_lt_self hc hs) (lt_mul_of_one_lt_right hc hs)

theorem intercept_formula (hc : 0 < c) (hs : 1 < s) (h : 4 < c/s) :
    intercept c s = (s^2 * radius (c*s)^2 - radius (c/s)^2) / (s^2 - 1) := by
  have h0 : 0 < s := by linarith
  have h1 : 0 < s^2 - 1 := by nlinarith
  have h2 := left_lt_right hc hs
  have h3 := sub_pos.mpr h2
  unfold intercept sqRoot
  rw [root_eq (h.trans h2),root_eq h]
  field_simp

theorem dintercept (hc : 0 < c) (hs : 1 < s) (h : 4 < c/s) :
    ∃ z > 0, HasDerivAt (intercept c) z s := by
  let a := fun x => c * x
  let b := fun x => c / x
  have h0 : 0 < s := by linarith
  have hp : b s < a s := left_lt_right hc hs
  have dv : HasDerivAt a (a s/s) s := by
    convert (hasDerivAt_id' s).const_mul c using 1
    simp [a,h0.ne']
  have dw : HasDerivAt b (-(b s)/s) s := by
    convert (hasDerivAt_const s c).div (hasDerivAt_id' s) h0.ne' using 1
    simp only [b]
    field_simp; ring
  have df := (dsqRoot (h.trans hp)).comp s dv
  have dg := (dsqRoot h).comp s dw
  have hd := (((dw.mul df).sub (dv.mul dg)).div (dv.sub dw) (sub_pos.mpr hp).ne').div_const
    (c^2)
  refine ⟨_,?_,hd⟩
  simp only [Pi.sub_apply,Pi.mul_apply,Function.comp_apply]
  have h1 : 0 < a s := mul_pos hc h0
  have h2 : 0 < b s := div_pos hc h0
  have h3 := sub_pos.mpr hp
  have p := trapezoid h hp
  exact lt_of_lt_of_eq
    (show 0 < a s * b s *
      ((a s-b s) * (tangent (a s) + tangent (b s)) - 2 * (sqRoot (a s) - sqRoot (b s))) /
      (s * (a s - b s)^2 * c^2) from
        div_pos (mul_pos (mul_pos h1 h2) p) (by positivity)) (by field_simp; ring)

theorem intercept_inc (hc : 0 < c) :
    StrictMonoOn (intercept c) (Ioo 1 (c/4)) := by
  apply increasing (convex_Ioo ..)
  intro s hs
  exact dintercept hc hs.1 ((lt_div_iff₀ (by linarith [hs.1])).mpr (by linarith [hs.2]))

end Cell
end HH
