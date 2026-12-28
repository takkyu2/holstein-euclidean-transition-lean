module

public import Holstein.StarChoice

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Macro Wall Wall.Model Tri

variable {d m N : ℕ} [NeZero m] {c H x y k u t q z : ℝ} {s : Cell.Spin}

/-- The side phaseIndex n + 3 runs through every length n + 600. -/
def phaseIndex (n : ℕ) := 597 + n

theorem phase_shape (n : ℕ) : 3 ≤ phaseIndex n + 3 ∧ 600 ≤ phaseIndex n + 3 :=
  by unfold phaseIndex;omega

theorem phase_large : Tendsto phaseIndex atTop atTop :=
  tendsto_atTop_mono (f:=id) (fun n => by dsimp [phaseIndex];omega) tendsto_id

theorem phase_length (n : ℕ) : phaseIndex n + 3 = n + 600 := by
  unfold phaseIndex
  omega

/-- Angular representations on the whole tail of the tori suffice for
the pressure corner in the thermodynamic limit. -/
theorem from_tail [NeZero N] (p : Meeting c H x y s) (hc : 1000000 ≤ c)
    (i : 2 ≤ d) (v : d ≤ 3) (hm : 100000 ≤ m) (ht : 0 < t)
    (hb : 1 ≤ beta c m t) (b : 1 ≤ k)
    (E : ∀ n : ℕ, Correction d N (phaseIndex n+3)) (a : ℕ → ℝ)
    (e : ∀ n, Tri.Small c (E n))
    (matchZ : ∀ n, ∀ u ∈ zone (32*c),
      perCell d m c t (tunedField (Fin m) c k (jump x y s) u) (phaseIndex n) =
        (ensemble p (E n) u).pressure + a n + (2*zc x y/jump x y s)*u) :
    ∃ u ∈ Wall.Model.middle (32*c),
      DensityStep d m c t (atTilt m c k t (jump x y s) u) (zc x y) s.1 := by
  have g (u : ℝ) (j : u ∈ zone (32*c)) :
      Tendsto (fun n => (ensemble p (E n) u).pressure + a n) atTop
        (𝓝 (residual d m c k t (jump x y s) (zc x y) u)) := by
    refine (((perCell_limit d m t (tunedField (Fin m) c k (jump x y s) u) hb).comp phase_large).sub_const
      (2*zc x y/jump x y s*u)).congr' (Eventually.of_forall fun n => ?_)
    exact sub_eq_of_eq_add (matchZ n u j)
  have G (n : ℕ) := cubic p hc v (e n)
  have y := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp
    ((tendsto_add_atTop_nat 3).comp phase_large)
  have z : Tendsto (fun n => Wall.Model.allowance (Tri.Spin N) (1+rangeField (32*c)) /
      (↑(phaseIndex n+3:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop y
  have a' (n : ℕ) := (G n).point i v
  obtain ⟨u,j,r⟩ := ridge_limit (f:=fun n x => (ensemble p (E n) x).pressure + a n)
    (G 0).field.base.nn g z (γ:=tolerance c+tolerance c) (fun n => by
      obtain ⟨y,s,j⟩ := a' n
      exact ⟨y,s,j.offset (a n)⟩)
  have f := location (k:=k) p (by linarith) hm ((cubic p hc v (e 0)).field.core j)
  refine ⟨u,j,latent p hc ht hb j ?_ r⟩
  exact mul_pos (scale_pos m ht) (by linarith only [(abs_le.mp f).1,b])

end Z8
end HH
