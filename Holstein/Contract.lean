module

public import Holstein.Polar

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace HH
namespace Cell


variable {x y c D h k : ℝ} {p q : ℝ × ℝ}

theorem tanh_cold_diff (hc : 1000000 ≤ c) (ha : c/64 ≤ x) (hb : x ≤ y) :
    16*c*|tanh x-tanh y| ≤ |x-y| := by
  rw [abs_of_nonpos (sub_nonpos.mpr (hyp_mono.monotone hb)),abs_of_nonpos (sub_nonpos.mpr hb)]
  rcases hb.eq_or_lt with e|e
  · simp [e]
  obtain ⟨u,hu,q⟩ := exists_hasDerivAt_eq_slope tanh (fun z => 1-tanh z^2) e
    (fun _ _ => (dhyp _).continuousAt.continuousWithinAt) (fun _ _ => dhyp _)
  have z := (cold_hyp hc (ha.trans hu.1.le)).2
  rw [q,← mul_div_assoc,div_lt_iff₀ (sub_pos.mpr e)] at z
  linarith

theorem hyp_diff (hc : 1000000 ≤ c) (ha : c/64 ≤ x) (hb : c/64 ≤ y) :
    16*c*|tanh x-tanh y| ≤ |x-y| := by
  rcases le_total x y with e|e
  · exact tanh_cold_diff hc ha e
  rw [abs_sub_comm (tanh x),abs_sub_comm x]
  exact tanh_cold_diff hc hb e

theorem field_diff {u v : ℝ} (hc : 1000000 ≤ c) (hD : D ∈ Icc (7:ℝ) 8)
    (e : 16*c*|x-y| ≤ |c*(h-D*u)-c*(k-D*v)|) : 16*|x-y| ≤ |h-k| + 8*|u-v| := by
  have hp : 0 < c := by linarith
  rw [show c*(h-D*u)-c*(k-D*v) = c*((h-k)-D*(u-v)) by ring,abs_mul,abs_of_pos hp,
    mul_comm 16,mul_assoc] at e
  have q := (le_of_mul_le_mul_left e hp).trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos (by linarith [hD.1] : 0 < D)] at q
  exact q.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hD.2 (abs_nonneg _)))

theorem win.dist (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c)
    (hh : h ∈ Icc 0 (D-1/32)) (hk : k ∈ Icc 0 (D-1/32))
    (a : win D c h p) (b : win D c k q) :
    4*(|p.1-q.1|+|p.2-q.2|) ≤ |h-k| := by
  obtain ⟨a1,a2⟩ := a.fixed hD hc hh
  obtain ⟨b1,b2⟩ := b.fixed hD hc hk
  have e := hyp_diff hc (good_left hD hc hh a.1.2.2) (good_left hD hc hk b.1.2.2)
  have f := hyp_diff hc (good_right hD hc hh a.1.1.1) (good_right hD hc hk b.1.1.1)
  rw [← a1,← b1] at e
  rw [tanh_neg,tanh_neg,← a2,← b2,
    show -p.2 - -q.2 = -(p.2-q.2) by ring,abs_neg,
    show -(c*(h-D*p.1)) - -(c*(k-D*q.1)) = -(c*(h-D*p.1)-c*(k-D*q.1)) by ring,abs_neg] at f
  linarith only [field_diff hc hD e,field_diff hc hD f]

theorem win.unique (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c)
    (hh : h ∈ Icc 0 (D-1/32)) (a : win D c h p) : p = bestPole D c h := by
  have e := win.dist hD hc hh hh a (best_win D c h)
  rw [sub_self,abs_zero] at e
  have u := abs_nonneg (p.1-(bestPole D c h).1)
  have v := abs_nonneg (p.2-(bestPole D c h).2)
  exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp (by linarith)))
    (sub_eq_zero.mp (abs_eq_zero.mp (by linarith)))

def axisSum (p : ℝ × ℝ) := p.1+p.2
def polar (D c h : ℝ) := poleValue D c h (bestPole D c h)

theorem win.sum (a : win D c h p) : |axisSum p| ≤ 1/1024 := by
  unfold axisSum
  rw [abs_le]
  constructor <;> linarith [a.1.1.1,a.1.1.2,a.1.2.1,a.1.2.2]

theorem polar_upper (D c h k : ℝ) :
    polar D c k - polar D c h ≤ -axisSum (bestPole D c h) * (k-h) := by
  have a := (best_win D c k).2 _ (best_win D c h).1
  have e : poleValue D c k (bestPole D c h) - poleValue D c h (bestPole D c h) =
      -axisSum (bestPole D c h) * (k-h) := by
    unfold poleValue freeCell axisSum pole
    ring
  unfold polar
  exact (sub_le_sub a le_rfl).trans_eq e

theorem polar_lip (D c h k : ℝ) : |polar D c k - polar D c h| ≤ |k-h|/1024 := by
  have u (x y : ℝ) : polar D c y - polar D c x ≤ |y-x|/1024 := by
    refine (polar_upper D c x y).trans ((le_abs_self _).trans ?_)
    rw [abs_mul,abs_neg]
    linarith only [mul_le_mul_of_nonneg_right (best_win D c x).sum (abs_nonneg (y-x))]
  have v := u k h
  rw [abs_sub_comm h k] at v
  exact abs_le.mpr ⟨by linarith,u h k⟩

theorem polar_cont (D c : ℝ) : Continuous (polar D c) := by
  rw [Metric.continuous_iff]
  intro x ε hp
  refine ⟨ε,hp,fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  linarith [polar_lip D c x y]

theorem polar_deriv (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c)
    (hh : h ∈ Ioo 0 (D-1/32)) :
    HasDerivAt (polar D c) (-axisSum (bestPole D c h)) h := by
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hh.1 hh.2),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds h hε)] with k hk hn he
  have d := win.dist hD hc (Ioo_subset_Icc_self hh) (Ioo_subset_Icc_self hk)
    (best_win D c h) (best_win D c k)
  have l := polar_upper D c h k
  have r := polar_upper D c k h
  rw [Metric.mem_ball,Real.dist_eq,abs_sub_comm] at he
  have q : |axisSum (bestPole D c h)-axisSum (bestPole D c k)| < ε := by
    unfold axisSum
    rw [add_sub_add_comm]
    refine lt_of_le_of_lt (abs_add_le ..) ?_
    linarith
  rw [abs_lt] at q
  rw [Real.dist_eq,slope_def_field,sub_neg_eq_add,abs_lt]
  change k ≠ h at hn
  rcases hn.lt_or_gt with e|e
  · constructor
    · rw [← sub_lt_iff_lt_add,lt_div_iff_of_neg (sub_neg.mpr e)]
      nlinarith
    rw [← lt_sub_iff_add_lt,div_lt_iff_of_neg (sub_neg.mpr e)]
    nlinarith
  constructor
  · rw [← sub_lt_iff_lt_add,lt_div_iff₀ (sub_pos.mpr e)]
    nlinarith
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ (sub_pos.mpr e)]
  nlinarith

end Cell
end HH
