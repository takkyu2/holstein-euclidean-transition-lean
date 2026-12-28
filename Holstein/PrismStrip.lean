module

public import Holstein.AnalyticHeat

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Prism

variable {f : ℂ → ℂ} {x y a b M A R s t h η : ℝ} {z : ℂ}

def Band (R M : ℝ) (f : ℂ → ℂ) :=
  ∀ z : ℂ, |z.im| ≤ R → ‖f z‖ ≤ M

def diff (f : ℂ → ℂ) (h : ℝ) (z : ℂ) := f (z+h)-f z

theorem holo (d : Differentiable ℂ f) (h : ℝ) : Differentiable ℂ (diff f h) :=
  (d.comp (differentiable_id.add (differentiable_const _))).sub d

theorem Band.step (w : Band R M f) (d : Differentiable ℂ f) (p : s+1/8 ≤ R)
    (h : ℝ) : Band s (16*M*|h|) (diff f h) := by
  intro z r
  have g : ‖f z‖ ≤ M := w z (by linarith)
  have v : dist (z+h) z = |h| := by
    rw [dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs]
  by_cases e : |h| < 1/8
  · have a : Set.MapsTo f (Metric.ball z (1/8)) (Metric.closedBall (f z) (2*M)) := by
      intro y b
      rw [Metric.mem_ball,dist_eq_norm] at b
      have t : |y.im| ≤ R := by
        have q := Complex.abs_im_le_norm (y-z)
        rw [Complex.sub_im] at q
        linarith only [abs_sub_abs_le_abs_sub y.im z.im,r,q,b,p]
      rw [Metric.mem_closedBall,dist_eq_norm,two_mul]
      exact (norm_sub_le ..).trans (add_le_add (w y t) g)
    have b := Complex.dist_le_div_mul_dist_of_mapsTo_ball d.differentiableOn a
      (z:=z+h) (Metric.mem_ball.mpr (v.trans_lt e))
    rw [v,dist_eq_norm] at b
    exact b.trans_eq (by ring)
  have q : ‖f (z+h)‖ ≤ M := w _ (by simpa using r.trans (by linarith : s ≤ R))
  exact (norm_sub_le ..).trans ((add_le_add q g).trans
    (by nlinarith only [le_of_not_gt e,(norm_nonneg _).trans g]))

end Prism
end HH
