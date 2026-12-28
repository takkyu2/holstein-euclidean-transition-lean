module

public import Holstein.CellModel
public import Holstein.Intercept

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace HH
namespace Cell


variable {x y r : ℝ}

theorem entropy_cont : Continuous entropy :=
  binEntropy_continuous.comp (by fun_prop : Continuous (fun u : ℝ => (1+u)/2))

theorem entropy_bound (hr : 0 ≤ r) (ht : r ≤ 1) : entropy r ∈ Icc 0 1 := by
  exact ⟨binEntropy_nonneg (by linarith) (by linarith),
    binEntropy_le_log_two.trans ((log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans
      (by norm_num))⟩

theorem entropy_one : entropy 1 = 0 := by simp [entropy,show ((1:ℝ)+1)/2 = 1 by norm_num]

theorem dentropy (hr : r ∈ Ioo (-1:ℝ) 1) : HasDerivAt entropy (-artanh r) r := by
  obtain ⟨p,q⟩ := hr
  have d := (hasDerivAt_binEntropy (p:= (1+r)/2) (by linarith) (by linarith)).comp r
    (((hasDerivAt_id' r).const_add 1).div_const 2)
  convert d using 1 <;> try rfl
  rw [artanh_eq_half_log ⟨p.le,q.le⟩,
    show 1-(1+r)/2 = (1-r)/2 by ring, log_div (by linarith : 1+r ≠ 0) (by linarith : 1-r ≠ 0),
    log_div (by linarith : 1-r ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
    log_div (by linarith : 1+r ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  ring

def score (y r : ℝ) := y*r + entropy r

theorem dscore (y : ℝ) (hr : r ∈ Ioo (-1:ℝ) 1) : HasDerivAt (score y) (y-artanh r) r := by
  simpa only [mul_one,sub_eq_add_neg] using!
    ((hasDerivAt_id' r).const_mul y).fun_add (dentropy hr)

theorem score_strict (y : ℝ) (hr : r ∈ Icc (-1:ℝ) 1) (hne : r ≠ tanh y) :
    score y r < score y (tanh y) := by
  have hc : Continuous (score y) := (continuous_const.mul continuous_id').add entropy_cont
  have hy : tanh y ∈ Ioo (-1:ℝ) 1 := ⟨neg_one_lt_tanh y,tanh_lt_one y⟩
  rcases hne.lt_or_gt with hl|hl
  · obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope (score y) (fun t => y-artanh t) hl
      hc.continuousOn (fun t ht => dscore y ⟨hr.1.trans_lt ht.1,ht.2.trans hy.2⟩)
    have hh := strictMonoOn_artanh (show u ∈ Ioo (-1:ℝ) 1 from
      ⟨hr.1.trans_lt hu.1,hu.2.trans hy.2⟩) hy hu.2
    rw [artanh_tanh] at hh
    have h := sub_pos.mpr hh
    rw [e,div_pos_iff_of_pos_right (sub_pos.mpr hl)] at h
    exact sub_pos.mp h
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope (score y) (fun t => y-artanh t) hl
    hc.continuousOn (fun t ht => dscore y ⟨hy.1.trans ht.1,ht.2.trans_le hr.2⟩)
  have hh := strictMonoOn_artanh hy (show u ∈ Ioo (-1:ℝ) 1 from
    ⟨hy.1.trans hu.1,hu.2.trans_le hr.2⟩) hu.1
  rw [artanh_tanh] at hh
  have h := sub_neg.mpr hh
  rw [e,div_lt_iff₀ (sub_pos.mpr hl),zero_mul] at h
  exact sub_neg.mp h

theorem score_max (y : ℝ) (hr : r ∈ Icc (-1:ℝ) 1) :
    score y r ≤ score y (tanh y) := by
  by_cases e : r = tanh y
  · rw [e]
  exact (score_strict y hr e).le

end Cell
end HH
