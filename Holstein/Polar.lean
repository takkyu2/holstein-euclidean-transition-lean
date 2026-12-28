module

public import Holstein.Branches

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace HH
namespace Cell


variable {D c h u v : ℝ} {p : ℝ × ℝ}

theorem entropy_neg (r : ℝ) : entropy (-r) = entropy r := by
  unfold entropy
  rw [show (1 + -r)/2 = 1-(1+r)/2 by ring, binEntropy_one_sub]

theorem entropy_pole (u : ℝ) : entropy (len (pole u)) = entropy u := by
  rw [len_pole]
  rcases le_total 0 u with a|a
  · rw [abs_of_nonneg a]
  rw [abs_of_nonpos a,entropy_neg]

def poleValue (D c h : ℝ) (p : ℝ × ℝ) := freeCell D c h (pole p.1) (pole p.2)

theorem pole_formula (D c h u v : ℝ) :
    poleValue D c h (u,v) = D*u*v - h*(u+v) - (entropy u + entropy v)/c := by
  unfold poleValue freeCell
  rw [entropy_pole,entropy_pole]
  simp [pole]

def win (D c h : ℝ) (p : ℝ × ℝ) :=
  p ∈ corners ∧ ∀ q ∈ corners, poleValue D c h p ≤ poleValue D c h q

theorem pole_exists (D c h : ℝ) : ∃ p, win D c h p := by
  have co : IsCompact corners := isCompact_Icc.prod isCompact_Icc
  have ne : corners.Nonempty := ⟨(1,-1),by constructor <;> norm_num,
    by constructor <;> norm_num⟩
  have cn : Continuous (poleValue D c h) := (free_cont D c h).comp
    (show Continuous (fun x : ℝ × ℝ => (pole x.1,pole x.2)) by unfold pole; fun_prop)
  obtain ⟨p,hp,a⟩ := co.exists_isMinOn ne cn.continuousOn
  exact ⟨p,hp,fun _ hq => a hq⟩

def bestPole (D c h : ℝ) := (pole_exists D c h).choose

theorem best_win (D c h : ℝ) : win D c h (bestPole D c h) :=
  (pole_exists D c h).choose_spec

theorem corners_valid (hp : p ∈ corners) : Valid (pole p.1) ∧ Valid (pole p.2) :=
  ⟨valid_pole ⟨by linarith [hp.1.1],hp.1.2⟩,valid_pole ⟨hp.2.1,by linarith [hp.2.2]⟩⟩

theorem good_left (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c)
    (hh : h ∈ Icc 0 (D-1/32)) (hv : v ≤ -1023/1024) :
    c/64 ≤ c*(h-D*v) := by
  have hv' : 1/64 ≤ h-D*v := by nlinarith [hh.1,hD.1]
  nlinarith

theorem good_right (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c)
    (hh : h ∈ Icc 0 (D-1/32)) (hu : 1023/1024 ≤ u) :
    c/64 ≤ -(c*(h-D*u)) := by nlinarith [axial_gap hD hh hu]

theorem pole_update (hc : 0 < c) (hb : u ∈ Icc (-1:ℝ) 1)
    (a : poleValue D c h (u,v) ≤ poleValue D c h (tanh (c*(h-D*v)),v)) :
    u = tanh (c*(h-D*v)) := by
  by_contra e
  have f := score_strict _ hb e
  unfold score at f
  rw [pole_formula,pole_formula] at a
  field_simp at a
  linarith

theorem win.fixed (a : win D c h p) (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c)
    (hh : h ∈ Icc 0 (D-1/32)) :
    p.1 = tanh (c*(h-D*p.2)) ∧ p.2 = tanh (c*(h-D*p.1)) := by
  obtain ⟨u,v⟩ := a.1
  have q := (cold_hyp hc (good_left hD hc hh v.2)).1
  have r := (cold_hyp hc (good_right hD hc hh u.1)).1
  rw [tanh_neg] at r
  constructor
  · exact pole_update (by linarith) ⟨by linarith [u.1],u.2⟩
      (a.2 (_,p.2) ⟨⟨q.le,(tanh_lt_one _).le⟩,v⟩)
  apply pole_update (by linarith) ⟨v.1,by linarith [v.2]⟩
  unfold poleValue
  rw [free_symm, free_symm D c h (pole (tanh _))]
  exact a.2 (p.1,tanh (c*(h-D*p.1))) ⟨u,⟨(neg_one_lt_tanh _).le,by
    change tanh (c*(h-D*p.1)) ≤ -1023/1024
    linarith⟩⟩

end Cell
end HH
