module

public import Holstein.Radial

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace HH
namespace Cell


variable {x y : ℝ}

theorem hyp_three : 3 / 4 < tanh 3 := by
  apply lt_of_lt_of_le _ (hyp_lower 3)
  rw [exp_neg, two_mul (3:ℝ), exp_add]
  have e := add_one_le_exp 3
  have : 8 < exp 3 * exp 3 := by nlinarith
  rw [← div_eq_mul_inv,lt_sub_comm,div_lt_iff₀ (by positivity)]
  linarith

theorem scale_lower (hx : 0 < x) : x < scale x := by
  rw [scale, lt_div_iff₀ (hyp_pos hx)]
  nlinarith [mul_pos hx (sub_pos.mpr (tanh_lt_one x))]

theorem root_exists (hy : 4 < y) : ∃ x, 3 < x ∧ scale x = y := by
  have hl : scale 3 < y := by
    refine lt_trans ?_ hy
    rw [scale,div_lt_iff₀ (hyp_pos (by norm_num))]
    linarith [hyp_three]
  have hc : ContinuousOn scale (Icc 3 y) := fun x h =>
    (dscale (by linarith [h.1] : 0 < x)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc (by linarith : 3 ≤ y) hc
    (show y ∈ Icc (scale 3) (scale y) from ⟨hl.le,(scale_lower (by linarith)).le⟩)
  exact ⟨x,hx.1.lt_of_ne (by intro he; rw [he,e] at hl; exact lt_irrefl _ hl),e⟩

def root (y : ℝ) := if h : 4 < y then (root_exists h).choose else 0

theorem root_spec (hy : 4 < y) : 3 < root y ∧ scale (root y) = y := by
  rw [root, dite_eq_left hy]
  exact (root_exists hy).choose_spec

theorem root_pos (hy : 4 < y) : 0 < root y := by linarith [(root_spec hy).1]

theorem root_unique (hx : 0 < x) (hy : 4 < y) (h : x = y * tanh x) : x = root y := by
  apply scale_inc.injOn hx (root_pos hy)
  rw [(root_spec hy).2, scale,div_eq_iff (hyp_pos hx).ne']
  exact h

theorem root_cont (hy : 4 < y) : ContinuousAt root y := by
  rw [ContinuousAt, tendsto_order]
  have h := root_pos hy
  constructor
  · intro a ha
    let z := max 3 a
    have hz : 0 < z := lt_max_of_lt_left (by norm_num)
    have hz' : z < root y := max_lt (root_spec hy).1 ha
    have e : scale z < y := (scale_inc hz h hz').trans_eq (root_spec hy).2
    filter_upwards [Ioi_mem_nhds hy, Ioi_mem_nhds e] with t ht he
    apply lt_of_le_of_lt (le_max_right (3:ℝ) a)
    exact (scale_inc.lt_iff_lt hz (root_pos ht)).mp (he.trans_eq (root_spec ht).2.symm)
  intro a ha
  have hpos := h.trans ha
  have e : y < scale a := (root_spec hy).2.symm.trans_lt (scale_inc h hpos ha)
  filter_upwards [Ioi_mem_nhds hy,Iio_mem_nhds e] with t ht he
  exact (scale_inc.lt_iff_lt (root_pos ht) hpos).mp ((root_spec ht).2.trans_lt he)

theorem droot (hy : 4 < y) : HasDerivAt root (slopeY (root y))⁻¹ y := by
  refine HasDerivAt.of_local_left_inverse (root_cont hy) (dscale (root_pos hy))
    (slopeY_pos (root_pos hy)).ne' ?_
  filter_upwards [Ioi_mem_nhds hy] with t ht using (root_spec ht).2

def radius (y : ℝ) := tanh (root y)

theorem dradius (hy : 4 < y) :
    HasDerivAt radius ((1 - radius y ^ 2) * (slopeY (root y))⁻¹) y :=
  (dhyp _).comp y (droot hy)

theorem radius_inc : StrictMonoOn radius (Ioi 4) :=
  increasing (convex_Ioi _) fun _ h => ⟨_,mul_pos (hyp_slope _)
    (inv_pos.mpr (slopeY_pos (root_pos h))),dradius h⟩

theorem radius_pos (hy : 4 < y) : 0 < radius y := hyp_pos (root_pos hy)

theorem root_eq (hy : 4 < y) : root y = y * radius y :=
  (div_eq_iff (radius_pos hy).ne').mp (root_spec hy).2

def sqRoot (y : ℝ) := root y ^ 2
def tangent (y : ℝ) := 2 * root y / slopeY (root y)
def curv (x : ℝ) := 2 * (slopeY x - x * accelY x) / slopeY x ^ 3

theorem dsqRoot (hy : 4 < y) : HasDerivAt sqRoot (tangent y) y := by
  convert (droot hy).pow 2 using 1 <;> try rfl
  simp only [tangent, div_eq_mul_inv, Nat.cast_ofNat,Nat.reduceSub,pow_one]

theorem dtangent (hy : 4 < y) : HasDerivAt tangent (curv (root y)) y := by
  have h := droot hy
  have hp := root_pos hy
  have hn := (slopeY_pos hp).ne'
  convert (h.const_mul 2).div ((dslopeY hp).comp y h) hn using 1 <;> try rfl
  simp only [curv,Function.comp_apply]
  field_simp

theorem dcurv (hx : 0 < x) : HasDerivAt curv
    (2 * (3 * x * accelY x ^ 2 - slopeY x * (x * thirdY x + 3 * accelY x)) /
      slopeY x ^ 4) x := by
  have hn := (slopeY_pos hx).ne'
  have d := dslopeY hx
  convert ((d.sub ((hasDerivAt_id' x).mul (daccelY hx))).const_mul 2).div
    (d.pow 3) (pow_ne_zero 3 hn) using 1 <;> try rfl
  simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Nat.cast_ofNat,Nat.reduceSub]
  field_simp
  ring

theorem curv_inc : StrictMonoOn (fun y => curv (root y)) (Ioi 4) := by
  apply increasing (convex_Ioi _)
  intro y hy
  have h := root_pos hy
  have hn := slopeY_pos h
  refine ⟨_,?_,(dcurv h).comp y (droot hy)⟩
  exact mul_pos (div_pos (mul_pos (by norm_num) (sub_pos.mpr
    (lt_of_lt_of_le (mul_neg_of_pos_of_neg hn (scale_third (root_spec hy).1.le))
      (by positivity)))) (by positivity)) (by positivity)

end Cell
end HH
