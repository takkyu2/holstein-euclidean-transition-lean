module

public import Holstein.Contract

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace HH
namespace Cell


variable {D c h : ℝ}

theorem radius_band (hc : 1000000 ≤ c) : radius c ∈ Ioo (1023/1024:ℝ) 1 := by
  have q : 4 < c := by linarith
  have u : 3/4 < radius c := hyp_three.trans (hyp_mono (root_spec q).1)
  exact ⟨(cold_hyp hc (show c/64 ≤ root c by rw [root_eq q]; nlinarith)).1,tanh_lt_one _⟩

theorem latitude_z (hD : D ∈ Icc (7:ℝ) 8) (hh : h ∈ Icc 0 (D-1/32)) :
    h/(D+1) ∈ Icc (0:ℝ) (9/10) := by
  have h0 : 0 < D+1 := by linarith [hD.1]
  exact ⟨div_nonneg hh.1 h0.le, (div_le_iff₀ h0).mpr (by linarith [hh.2,hD.2])⟩

theorem latitude_len (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c)
    (hh : h ∈ Icc 0 (D-1/32)) :
    let S := latitude D h (radius c)
    Valid S ∧ len S = radius c ∧ 1/3 < S.2 ∧ S.2^2 = radius c ^ 2 - (h/(D+1))^2 := by
  have hr := radius_band hc
  have hz := latitude_z hD hh
  have p : 1/9 < radius c ^ 2 - (h/(D+1))^2 := by nlinarith [hr.1,hz.1,hz.2]
  have e := sq_sqrt (by linarith : 0 ≤ radius c ^ 2 - (h/(D+1))^2)
  dsimp only [latitude,Valid,len]
  refine ⟨⟨sqrt_nonneg _,?_⟩,?_,?_,e⟩
  · nlinarith [hr.1,hr.2]
  · rw [e,add_sub_cancel,sqrt_sq (by linarith [hr.1])]
  nlinarith [sqrt_nonneg (radius c ^ 2 - (h/(D+1))^2)]

def paired (D c h : ℝ) :=
  -radius c ^ 2 - h^2/(D+1) - (2*entropy (radius c))/c

theorem paired_eq (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c) (hh : h ∈ Icc 0 (D-1/32)) :
    freeCell D c h (latitude D h (radius c)) (latitude D h (radius c)) = paired D c h := by
  obtain ⟨_,e,_,f⟩ := latitude_len hD hc hh
  have h0 : 0 < D+1 := by linarith [hD.1]
  unfold freeCell paired
  rw [e,← sq, f]
  dsimp only [latitude]
  field_simp
  ring

theorem paired_deriv (D c h : ℝ) :
    HasDerivAt (paired D c) (-2*(h/(D+1))) h := by
  have q := ((((hasDerivAt_id' h).fun_pow 2).div_const (D+1)).const_sub (-radius c ^ 2)).sub_const
    (2*entropy (radius c)/c)
  convert q using 1 <;> try rfl
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem polar_bound (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c) (hh : h ∈ Icc 0 (D-1/32)) :
    -D - 2/c ≤ polar D c h ∧ polar D c h ≤ -D := by
  let p := bestPole D c h
  have a : win D c h p := best_win D c h
  have hp : 0 < c := by linarith
  constructor
  · obtain ⟨v,w⟩ := corners_valid a.1
    have q : (entropy (len (pole p.1))+entropy (len (pole p.2)))/c ≤ 2/c :=
      div_le_div_of_nonneg_right (by linarith [v.ent.2,w.ent.2]) hp.le
    have f : D*p.1*p.2 - h*(p.1+p.2) ≥ -D := by
      have t : D*p.1 ≤ D := by nlinarith [hD.1,a.1.1.2]
      have u : p.2 ≤ 0 := by linarith [a.1.2.2]
      nlinarith only [mul_le_mul_of_nonpos_right t u,
        mul_nonneg (sub_nonneg.mpr (show h ≤ D by linarith [hh.2]))
          (by linarith [a.1.2.1] : 0 ≤ 1+p.2),
        mul_nonneg hh.1 (sub_nonneg.mpr a.1.1.2)]
    change -D-2/c ≤ poleValue D c h p
    unfold poleValue freeCell
    dsimp only [pole] at q ⊢
    linarith
  refine (a.2 (1,-1) ⟨by constructor <;> norm_num,by constructor <;> norm_num⟩).trans_eq ?_
  rw [pole_formula,entropy_neg,entropy_one]
  ring

def gap (D c h : ℝ) := paired D c h - polar D c h

theorem gap_cont (D c : ℝ) : Continuous (gap D c) :=
  (continuous_iff_continuousAt.mpr fun h => (paired_deriv D c h).continuousAt).sub (polar_cont D c)

theorem gap_band (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c) (hh : h ∈ Icc 0 (D-1/32)) :
    |gap D c h - (D-1-h^2/(D+1))| ≤ 1/256 := by
  have hp : 0 < c := by linarith
  obtain ⟨q,u⟩ := polar_bound hD hc hh
  obtain ⟨r,s⟩ := radius_band hc
  obtain ⟨a,b⟩ := entropy_bound (by linarith : 0 ≤ radius c) s.le
  have f : 2/c ≤ 1/1024 := by rw [div_le_iff₀ hp]; linarith
  have e : 2*entropy (radius c)/c ≤ 2/c := div_le_div_of_nonneg_right (by linarith) hp.le
  have g : 0 ≤ 2*entropy (radius c)/c := by positivity
  unfold gap paired
  rw [abs_le]
  constructor <;> nlinarith

end Cell
end HH
