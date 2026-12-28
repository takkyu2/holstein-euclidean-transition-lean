module

public import Holstein.Tilt

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace HH
namespace Cell


variable {D c h s Z : ℝ}

def gain (c Z s : ℝ) := s*(Z-radius (c*s)^2)/2 - entropy (radius (c*s))/c
def profile (c Z s : ℝ) := gain c Z s + gain c Z (1/s)

theorem dgain (_hc : 0 < c) (hs : 4 < c*s) (Z : ℝ) :
    HasDerivAt (gain c Z) ((Z-radius (c*s)^2)/2) s := by
  have p := (dradius hs).comp s ((hasDerivAt_id' s).const_mul c)
  have e := dentropy (show radius (c*s) ∈ Ioo (-1:ℝ) 1 from
    ⟨neg_one_lt_tanh _,tanh_lt_one _⟩)
  have d := (((hasDerivAt_id' s).fun_mul ((p.fun_pow 2).const_sub Z)).div_const 2).fun_sub
    ((e.comp s p).div_const c)
  have f : artanh (radius (c*s)) = c*s*radius (c*s) :=
    (artanh_tanh _).trans (root_eq hs)
  convert d using 1 <;> try rfl
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one,f]
  field_simp
  ring

theorem dprofile (hc : 0 < c) (hs : 1 < s) (h : 4 < c/s) (Z : ℝ) :
    HasDerivAt (profile c Z)
      (((s^2-1) * (Z-intercept c s))/(2*s^2)) s := by
  have hp : 0 < s := by linarith
  have h1 : 0 < s^2-1 := by nlinarith
  have h2 := h.trans (left_lt_right hc hs)
  have eq : c*(1/s) = c/s := by ring
  have f := (dgain hc h2 Z).fun_add
    ((dgain hc (eq.symm ▸ h : 4 < c*(1/s)) Z).comp s
      ((hasDerivAt_const s 1).fun_div (hasDerivAt_id' s) hp.ne'))
  convert f using 1 <;> try rfl
  rw [eq,intercept_formula hc hs h]
  field_simp
  ring

theorem profile_repr (c Z s : ℝ) : profile c Z s =
    (s*(Z-radius (c*s)^2)+(Z-radius (c/s)^2)/s)/2 -
      (entropy (radius (c*s))+entropy (radius (c/s)))/c := by
  rw [profile,gain,gain,show c*(1/s) = c/s by ring]
  ring

theorem profile_no_min (hc : 0 < c) (hs : 1 < s) (h : 4 < c/s)
    (e : Z = intercept c s) : ¬IsLocalMin (profile c Z) s := by
  intro hm
  have hp : 0 < s := by linarith
  have h1 : s < c/4 := by linarith [(lt_div_iff₀ hp).mp h]
  have he : ∀ᶠ t in 𝓝 s, t < c/4 ∧ profile c Z s ≤ profile c Z t :=
    (eventually_lt_nhds h1).and hm
  obtain ⟨b,hb,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (show {t | t < c/4 ∧ profile c Z s ≤ profile c Z t} ∈ 𝓝[>] s from
      mem_nhdsWithin_of_mem_nhds he)
  obtain ⟨t,ht,hb'⟩ := exists_between hb
  obtain ⟨ht',hle⟩ := hu ⟨ht,hb'⟩
  let fp := fun r => (r^2-1) * (Z-intercept c r)/(2*r^2)
  have hd (r : ℝ) (hr : r ∈ Icc s t) : HasDerivAt (profile c Z) (fp r) r := by
    exact dprofile hc (hs.trans_le hr.1) ((lt_div_iff₀ (hp.trans_le hr.1)).mpr
      (by linarith [hr.2])) Z
  obtain ⟨x,hx,q⟩ := exists_hasDerivAt_eq_slope _ fp ht
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => hd r (Ioo_subset_Icc_self hr))
  have hl : Z < intercept c x :=
    e.trans_lt (intercept_inc hc ⟨hs,h1⟩ ⟨hs.trans hx.1,hx.2.trans ht'⟩ hx.1)
  have hx0 := hp.trans hx.1
  have hneg : fp x < 0 := div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by nlinarith [hs.trans hx.1]) (sub_neg.mpr hl)) (by positivity)
  exact hneg.not_ge (q.symm ▸ div_nonneg (sub_nonneg.mpr hle) (sub_pos.mpr ht).le)

end Cell
end HH
