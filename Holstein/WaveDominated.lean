module

public import Holstein.WaveGrow

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {f g h : ℝ → ℝ}

def major (c M : ℝ) (x : ℝ) := exp M * exp (-c*x^2)

theorem major_int {c : ℝ} (a : 0 < c) (M : ℝ) : Integrable (major c M) :=
  (integrable_exp_neg_mul_sq a).const_mul _

theorem bounded {c M : ℝ} {x : ℝ} (b : c*x^2-M ≤ f x) :
    ‖boltz f x‖ ≤ major c M x := by
  rw [boltz,Real.norm_eq_abs,abs_of_pos (exp_pos _),major,← exp_add,exp_le_exp];linarith

theorem valid {k : ℝ} (a : 0 < k) (h : Continuous f) (b : Bowl k f) : Valid f := by
  obtain ⟨M,u⟩ := bowl_floor a h b
  exact ⟨fun _ => exp_pos _,h.neg.rexp,(major_int (by positivity : 0 < k/4) M).mono'
    h.neg.rexp.aestronglyMeasurable (Eventually.of_forall fun x => bounded (u x))⟩

theorem free_cont (U : ℝ → ℝ → ℝ) (c : ∀ x, Continuous (U x))
    (d : ∀ t, Continuous (fun x => U x t)) {k : ℝ} (a : 0 < k)
    (b : ∀ x, Bowl k (U x)) (z : ∀ x, ∃ C : ℝ, ∀ l : ℝ, |l| ≤ 1 → ∀ t,
      -C ≤ U (x+l) t + U (x-l) 0 - 2 * U x (t/2)) :
    Continuous (fun x => free (U x)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have j := Density.size (valid a (c x) (b x))
  apply ContinuousAt.neg
  refine ContinuousAt.log ?_ j.ne'
  obtain ⟨M,u⟩ := bowl_floor a (c x) (b x)
  obtain ⟨C,w⟩ := z x
  refine continuousAt_of_dominated (F:=fun x => boltz (U x))
    (Eventually.of_forall fun i => (c i).neg.rexp.aestronglyMeasurable) ?_
    (major_int (by positivity : 0 < k/8) (2*M+C+U x 0+1))
    (Eventually.of_forall fun t => (d t).neg.rexp.continuousAt)
  have q : ContinuousAt (fun y => U (x-(y-x)) 0) x :=
    (d 0).continuousAt.comp (by fun_prop : ContinuousAt (fun y => x-(y-x)) x)
  have v := q.eventually (gt_mem_nhds
    (show U (x-(x-x)) 0 < U x 0+1 by simp))
  filter_upwards [v,Metric.ball_mem_nhds x zero_lt_one] with y t l
  rw [Metric.mem_ball,Real.dist_eq] at l
  refine Eventually.of_forall fun s => bounded ?_
  have r := w _ l.le s
  rw [add_sub_cancel] at r
  linarith [u (s/2)]

end Wave
end HH
