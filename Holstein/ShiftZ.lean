module

public import Holstein.Switch

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace HH
namespace Cell


variable {D c h p : ℝ}

theorem entropy_sandwich (hp : 0 < p) (hq : p < 1) :
    p * (-log p) ≤ binEntropy p ∧ binEntropy p ≤ p * (1-log p) := by
  have q : 0 < 1-p := by linarith
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold negMulLog
  have f := log_neg q (by linarith)
  have e := log_le_sub_one_of_pos (inv_pos.mpr q)
  rw [log_inv] at e
  have v := mul_le_mul_of_nonneg_left e q.le
  rw [mul_sub,mul_inv_cancel₀ q.ne'] at v
  constructor <;> nlinarith

theorem small_exp (hc : 1000000 ≤ c) : exp (-(c/2)) < 1/2048 := by
  rw [exp_neg,← one_div,one_div_lt_one_div (by positivity) (by norm_num)]
  linarith [add_one_le_exp (c/2)]

theorem paired_correction (hc : 1000000 ≤ c) :
    2 * entropy (radius c) / c ≤ 4 * exp (-c) := by
  have hp : 0 < c := by linarith
  have q : 4 < c := by linarith
  have r := radius_band hc
  have b : (1 + -radius c)/2 ≤ exp (-c) := by
    have e : exp (-(2*root c)) ≤ exp (-c) := exp_monotone
      (by rw [root_eq q]; nlinarith [r.1])
    have t : 1-2*exp (-(2*root c)) ≤ radius c := hyp_lower _
    linarith
  have f : exp (-c) ≤ 2⁻¹ := by
    linarith [small_exp hc,exp_monotone (by linarith : -c ≤ -(c/2))]
  have v := binEntropy_strictMonoOn.monotoneOn
    (show (1 + -radius c)/2 ∈ Icc (0:ℝ) (2⁻¹) from
      ⟨by linarith [r.2],b.trans f⟩) ⟨(exp_pos _).le,f⟩ b
  have a := (entropy_sandwich (exp_pos (-c)) (by linarith)).2
  rw [log_exp] at a
  rw [← entropy_neg,entropy,div_le_iff₀ hp]
  nlinarith [exp_pos (-c)]

theorem classical_range (hD : D ∈ Icc (7:ℝ) 8) :
    √(D^2-1) ∈ Ioo (D-1/8) (D-1/32) := by
  have u := sq_sqrt (by nlinarith [hD.1] : 0 ≤ D^2-1)
  have v := sqrt_nonneg (D^2-1)
  constructor <;> nlinarith [hD.1,hD.2]

theorem positive_shift (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c) :
    0 < gap D c (√(D^2-1)) := by
  let b := √(D^2-1)
  let p := exp (-(c/2))
  have e : exp (-c) = p^2 := by
    unfold p
    rw [sq,← exp_add]; congr 1; ring
  have pn : 0 < p := exp_pos _
  have pt : p < 1/2048 := small_exp hc
  have cp : 0 < c := by linarith
  have q : (1,2*p-1) ∈ corners :=
    ⟨by constructor <;> norm_num,by simp only [mem_Icc]; constructor <;> linarith⟩
  have t : p*(c/2) ≤ entropy (2*p-1) := by
    have u := (entropy_sandwich pn (by linarith)).1
    rw [entropy,show (1+(2*p-1))/2 = p by ring]
    rwa [show log p = -(c/2) from log_exp _,neg_neg] at u
  have j : p/2 ≤ entropy (2*p-1)/c := (le_div_iff₀ cp).mpr (by linarith)
  have r : polar D c b ≤ -D-p/4 := by
    refine ((best_win D c b).2 _ q).trans ?_
    rw [pole_formula,entropy_one,zero_add]
    have hl : D-1/8 < b := (classical_range hD).1
    nlinarith
  have h0 : 0 < D+1 := by linarith [hD.1]
  have z : b^2/(D+1) = D-1 := by
    rw [div_eq_iff h0.ne',show b^2 = D^2-1 from sq_sqrt (by nlinarith [hD.1])]
    ring
  have u : 2 * entropy (radius c) / c ≤ 4*p^2 := e ▸ paired_correction hc
  change 0 < gap D c b
  rw [gap,paired,z]
  nlinarith [hyp_slope (root c),show 1-radius c ^ 2 > 0 from hyp_slope _]

theorem shift_upper (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c)
    (hh : h ∈ Icc (D-1/8) (D-1/32)) (e : gap D c h = 0) :
    h < √(D^2-1) + 4/c := by
  let z := √(D^2-1)
  have hp : 0 < c := by linarith
  have hz : 0 < z := by linarith [(classical_range hD).1,hD.1]
  have q : 4 < c := by linarith
  have l := (polar_bound hD hc (show h ∈ Icc 0 (D-1/32) from
    ⟨by linarith [hh.1,hD.1],hh.2⟩)).1
  have t : c/64 ≤ root c := by rw [root_eq q]; nlinarith [(radius_band hc).1]
  have b : c * (1-radius c ^ 2) < 1/16 := (cold_hyp hc t).2
  have u : 0 ≤ entropy (radius c) :=
    (entropy_bound (by linarith [(radius_band hc).1]) (radius_band hc).2.le).1
  have n : 0 ≤ 2*entropy (radius c)/c := by positivity
  have v : h^2/(D+1) < D-1 + 4/c := by
    rw [gap,paired] at e
    have i := (lt_div_iff₀ hp).mpr (show (1-radius c ^ 2)*c < 1/16 by linarith)
    linarith [show 1/16/c + 2/c < 4/c by rw [← add_div,div_lt_div_iff_of_pos_right hp]; norm_num]
  have d : 0 < D+1 := by linarith [hD.1]
  rw [div_lt_iff₀ d] at v
  change h < z + 4/c
  by_contra! f
  have g : D+1 < h+z := by
    have h0 : D-1/8 < z := (classical_range hD).1
    linarith [hh.1,hD.1]
  have m := mul_le_mul (show 4/c ≤ h-z by linarith) g.le d.le (by linarith [show 0 < 4/c by positivity])
  have fz : z^2 = D^2-1 := sq_sqrt (by nlinarith [hD.1])
  nlinarith

end Cell
end HH
