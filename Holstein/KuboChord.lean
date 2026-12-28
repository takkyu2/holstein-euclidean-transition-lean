module

public import Holstein.KuboMean

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Kubo

open Heat Flow Matrix Word

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {H U : Op I} {s : ℝ}

omit [DecidableEq I] in
theorem blend_chord (H U : Op I) (β : ℝ) (h : s ∈ Set.Icc (0:ℝ) 1) (i j : I) :
    blend H U β s i j ≤
      Heat.prob H U β i - s * (Heat.prob H U β i - Heat.prob H U β j) := by
  rw [blend,Heat.prob,Heat.prob,← sub_div,← mul_div_assoc,← sub_div]
  apply div_le_div_of_nonneg_right _ (Z_pos ..).le
  simp only [weight,← exp_add]
  have c := convexOn_exp.2 (Set.mem_univ (-β * ev (U i) H)) (Set.mem_univ (-β * ev (U j) H))
    (sub_nonneg.mpr h.2) h.1 (by ring)
  simp only [smul_eq_mul] at c
  convert c using 1 <;> ring_nf

theorem band_chord (a : Hᵀ = H) (u : Resolves H U) (A : Op I) (β : ℝ)
    (t : s ∈ Set.Icc (0:ℝ) 1) :
    band H A β s ≤ Heat.average H U β (fun i => mass (A *ᵥ U i)) -
      s * Heat.average H U β (fun i => ev (U i) (br Aᵀ A)) := by
  rw [band_panel a u,mass_panel u,comm_panel u,← panel_sub]
  exact panel_mono _ _ (blend_chord H U β t)

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {K : ℕ} {w : Edge X → ℝ} {t μ β : ℝ} {W : Op (Basis X K)}

theorem same_time_min (u : Resolves (ham K w t μ) W) (β : ℝ) :
    -(2/vol X) ≤ Heat.average (ham K w t μ) W β (fun i => ev (W i)
      (br (annihilate X K)ᵀ (annihilate X K))) := by
  refine le_trans (av_const (ham K w t μ) W β _).symm.le ?_
  exact av_le _ _ _ fun i => by
    have r := (abs_le.mp ((normalized_comm X K).expect (W i))).1
    rwa [u.1.mass_eq,mul_one] at r

theorem strip_upper (w : Edge X → ℝ) (t β μ : ℝ) (K : ℕ)
    (i : s ∈ Set.Icc (0:ℝ) 1) :
    strip w t β μ K s ≤ squareAt w t β μ K + 2 / vol X := by
  have a := ham_sym K w t μ
  have u := complete a
  refine (band_chord a u (annihilate X K) β i).trans ?_
  rw [squareAt,Osc.gibbs a u]
  have k := mul_le_mul_of_nonneg_left (same_time_min u β) i.1
  have r := mul_le_of_le_one_left (show 0 ≤ 2 / vol X by have := vol_pos X; positivity) i.2
  linarith only [k,r]

end Kubo
end HH
