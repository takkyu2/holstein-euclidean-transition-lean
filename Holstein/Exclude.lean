module

public import Holstein.Profile

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace HH
namespace Cell


variable {D c h s Z : ℝ} {A B : Spin}

/-- For a noncollinear stationary point with s > 1, vary both radii and
choose the polar angles by refitting to their ratio. The fit is local. -/
theorem nearby_trial (hD : 1 < D) (hc : 0 < c) (hs : 1 < s) (hy : 4 < c/s)
    (hr : radius (c*s)^2 < threshold D h) (ht : radius (c/s)^2 < threshold D h)
    (hp : axisA D h s ^ 2 < radius (c*s)^2)
    (eq : threshold D h - radius (c/s)^2 = s^2*(threshold D h-radius (c*s)^2)) :
    ∀ᶠ u in 𝓝 s, ∃ X Y, Valid X ∧ Valid Y ∧
      freeCell D c h X Y ≤ -D * threshold D h + profile c (threshold D h) u := by
  have ps : 0 < s := by linarith
  let r := fun u => radius (c*u)
  let t := fun u => radius (c/u)
  let z := threshold D h
  let k := fun u => fit z (r u) (t u)
  have u0 := hy.trans (left_lt_right hc hs)
  have cr : ContinuousAt r s :=
    (dradius u0).continuousAt.comp (by fun_prop : ContinuousAt (fun u => c*u) s)
  have ct : ContinuousAt t s :=
    (dradius hy).continuousAt.comp (continuousAt_const.div (continuousAt_id' s) ps.ne' : ContinuousAt (fun u => c/u) s)
  have he : k s = s := fit_eq hr eq ps
  have ck : ContinuousAt k s :=
    (((ct.pow 2).const_sub z).div ((cr.pow 2).const_sub z) (sub_pos.mpr hr).ne').sqrt
  have hn : k s ≠ 0 := by rw [he]; exact ps.ne'
  have ca : ContinuousAt (fun u => axisA D h (k u)^2) s := by
    unfold axisA
    exact ((continuousAt_const.mul ((ck.inv₀ hn).const_sub D)).div_const _).pow 2
  have ep : ∀ᶠ u in 𝓝 s, axisA D h (k u)^2 < r u ^ 2 :=
    ca.eventually_lt (cr.pow 2) (by rw [he]; exact hp)
  filter_upwards [ep,(cr.pow 2).eventually_lt_const hr,(ct.pow 2).eventually_lt_const ht,
    cr.eventually_const_lt (radius_pos u0),ct.eventually_const_lt (radius_pos hy),
    Ioi_mem_nhds ps] with u hu hu1 hu2 pr pt pu
  obtain ⟨p,e,b⟩ := fit_upper hu1 hu2 pu
  obtain ⟨X,Y,hx,hy',ex⟩ := make_tilt hD p ⟨pr,(tanh_lt_one _).le⟩
    ⟨pt,(tanh_lt_one _).le⟩ hu e c
  refine ⟨X,Y,hx,hy',?_⟩
  rw [ex,profile_repr]
  dsimp only [r,t,z] at *
  linarith only [b]

theorem noncollinear_exclusion (hD : 1 < D) (hc : 0 < c)
    (m : Minimizes D c h A B) (ha : 0 < A.2) (hs : 1 < s) (hy : 4 < c/s)
    (ra : len A = radius (c*s)) (rb : len B = radius (c/s))
    (aa : s * A.1 = h-D*B.1) (ab : 1/s * B.1 = h-D*A.1)
    (eq : s * A.2 = B.2) : False := by
  let z := threshold D h
  have ps : 0 < s := by linarith
  obtain ⟨a,b⟩ := solve_axes hD ps aa ab
  have e := tilt_radii hD ps a b eq
  rw [ra,rb] at e
  have e' : z = intercept c s := by
    rw [intercept_formula hc hs hy,eq_div_iff (by nlinarith : s^2-1 ≠ 0)]
    unfold z
    linear_combination -e
  have inc := radius_inc hy (hy.trans (left_lt_right hc hs)) (left_lt_right hc hs)
  have hr : radius (c*s)^2 < z := by
    have p : 0 < (s^2-1)*(z-radius (c*s)^2) := by
      unfold z
      nlinarith only [e, mul_pos (sub_pos.mpr inc)
        (add_pos (radius_pos (hy.trans (left_lt_right hc hs))) (radius_pos hy))]
    exact sub_pos.mp (pos_of_mul_pos_right p (by nlinarith))
  have ht : radius (c/s)^2 < z := by nlinarith [radius_pos hy]
  have hp : axisA D h s ^ 2 < radius (c*s)^2 := by
    rw [← ra,← a,len_sq]
    nlinarith
  have val : freeCell D c h A B = -D * z + profile c z s := by
    rw [tilt_value hD ps a b eq,ra,rb,profile_repr]
    unfold z
    rw [e]
    field_simp
    ring
  apply profile_no_min hc hs hy e'
  filter_upwards [nearby_trial hD hc hs hy hr ht hp e] with u hu
  obtain ⟨X,Y,hx,hy',f⟩ := hu
  exact le_of_add_le_add_left (val.symm.le.trans ((m.2.2 X Y hx hy').trans f))

end Cell
end HH
