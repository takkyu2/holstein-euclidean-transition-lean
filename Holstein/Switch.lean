module

public import Holstein.LatitudeZ

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace HH
namespace Cell


variable {D c h x y : ℝ}

theorem before_band (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c)
    (hh : h ∈ Icc 0 (D-1/8)) : 0 < gap D c h := by
  have p := (abs_le.mp (gap_band hD hc ⟨hh.1,by linarith [hh.2]⟩)).1
  have d : 0 < D+1 := by linarith [hD.1]
  have f : h^2/(D+1) < D-1-1/256 := by
    rw [div_lt_iff₀ d]
    nlinarith [hh.1,hh.2,hD.1]
  linarith

theorem after_band (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c) :
    gap D c (D-1/32) < 0 := by
  have p := (abs_le.mp (gap_band hD hc ⟨by linarith [hD.1],le_rfl⟩)).2
  have d : 0 < D+1 := by linarith [hD.1]
  have f : D-1+1/256 < (D-1/32)^2/(D+1) := by
    rw [lt_div_iff₀ d]
    nlinarith [hD.2]
  linarith

theorem gap_dec (hD : D ∈ Icc (7:ℝ) 8) (hx : D-1/8 ≤ x) (hxy : x < y) (c : ℝ) :
    8/5 * (y-x) < gap D c x - gap D c y := by
  have u := polar_lip D c x y
  rw [abs_of_pos (sub_pos.mpr hxy),abs_le] at u
  have d : 0 < D+1 := by linarith [hD.1]
  have b : 17/10 * (y-x) < y^2/(D+1) - x^2/(D+1) := by
    rw [← sub_div,lt_div_iff₀ d]
    have e : 0 < y+x-17/10*(D+1) := by linarith [hD.1]
    nlinarith only [mul_pos e (sub_pos.mpr hxy)]
  unfold gap paired
  linarith

theorem gap_cross (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c) :
    ∃ H ∈ Ioo (D-1/8) (D-1/32), gap D c H = 0 ∧
    (∀ x ∈ Ico 0 H, 0 < gap D c x) ∧ (∀ y ∈ Ioi H, gap D c y < 0) := by
  have l := before_band hD hc ⟨by linarith [hD.1],le_rfl⟩
  have r := after_band hD hc
  obtain ⟨H,m,e⟩ := intermediate_value_Icc' (by linarith : D-1/8 ≤ D-1/32)
    (gap_cont D c).continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨r.le,l.le⟩)
  have hl : D-1/8 < H := m.1.lt_of_ne (by intro he; rw [he,e] at l; exact lt_irrefl _ l)
  have hr : H < D-1/32 := m.2.lt_of_ne (by intro he; rw [← he,e] at r; exact lt_irrefl _ r)
  refine ⟨H,⟨hl,hr⟩,e,?_,?_⟩
  · intro x hx
    rcases le_total x (D-1/8) with h|h
    · exact before_band hD hc ⟨hx.1,h⟩
    linarith [hx.2,gap_dec hD h hx.2 c]
  intro y hy
  linarith [show H < y from hy,gap_dec hD hl.le hy c]

def excessPole (D c h : ℝ) := axisSum (bestPole D c h) / 2

theorem excess_bounds (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c)
    (hh : h ∈ Icc 0 (D-1/32)) : excessPole D c h ∈ Icc 0 (1/2048) := by
  let p := bestPole D c h
  have e := best_win D c h
  have hb := (abs_le.mp e.sum).2
  unfold excessPole
  refine ⟨?_,by linarith⟩
  have f : (-p.2,-p.1) ∈ corners := by
    have hp : p ∈ corners := e.1
    simp only [corners,mem_prod,mem_Icc]
    constructor <;> constructor <;> linarith [hp.1.1,hp.1.2,hp.2.1,hp.2.2]
  have q := e.2 _ f
  change poleValue D c h (p.1,p.2) ≤ _ at q
  rw [pole_formula,pole_formula,entropy_neg,entropy_neg] at q
  rcases hh.1.eq_or_lt with h0|h0
  · have w : win D c h (-p.2,-p.1) := by
      have t : poleValue D c h (-p.2,-p.1) = poleValue D c h (p.1,p.2) := by
        rw [pole_formula,pole_formula,entropy_neg,entropy_neg,← h0]
        ring
      exact ⟨f,fun i hi => t.le.trans (e.2 i hi)⟩
    have r := congrArg Prod.fst (win.unique hD hc hh w)
    change -p.2 = p.1 at r
    change 0 ≤ (p.1+p.2)/2
    linarith
  change 0 ≤ (p.1+p.2)/2
  rw [add_comm (entropy p.2)] at q
  by_contra! hn
  have hn' : p.1+p.2 < 0 := by linarith
  linarith [mul_neg_of_pos_of_neg h0 hn']

theorem latent_bounds (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c)
    (hh : h ∈ Icc (D-1/8) (D-1/32)) :
    h/(D+1) - excessPole D c h ∈ Icc (4/5:ℝ) (9/10) := by
  have d : 0 < D+1 := by linarith [hD.1]
  have f : 17/20 ≤ h/(D+1) := by rw [le_div_iff₀ d]; linarith [hD.1,hh.1]
  have hu : h ∈ Icc 0 (D-1/32) := ⟨by linarith [hh.1,hD.1],hh.2⟩
  obtain ⟨a,b⟩ := excess_bounds hD hc hu
  constructor <;> linarith [(latitude_z hD hu).2]

end Cell
end HH
