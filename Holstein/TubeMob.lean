module

public import Holstein.Subweight

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Fold

open Word Matrix

open Gas Wall Wall.Model Tri

variable {c : ℝ} {V : Type} {f : ℂ → Finset V → ℂ}

def tube (c : ℝ) := Metric.ball (0:ℂ) (rangeField (32*c)+1)
def margin (c : ℝ) := Net.dilute * (tolerance c/2)

theorem in_tube {u : ℝ} (h : u ∈ zone (32*c)) :
    Metric.ball (u:ℂ) 1 ⊆ tube c := by
  intro z j
  rw [tube,Metric.mem_ball]
  have g : |u| ≤ rangeField (32*c) := abs_le.mpr h
  have r := dist_triangle z (u:ℂ) 0
  rw [dist_zero_right (u:ℂ),Complex.norm_real,Real.norm_eq_abs] at r
  rw [Metric.mem_ball] at j
  linarith

theorem near_tube {u : ℝ} (h : u ∈ zone (32*c)) : (u:ℂ) ∈ tube c :=
  in_tube h (Metric.mem_ball_self zero_lt_one)

theorem steep {F : ℂ → ℂ} {M u v : ℝ} (d : DifferentiableOn ℂ F (tube c))
    (g : ∀ z ∈ tube c, ‖F z‖ ≤ M) (p : u ∈ zone (32*c)) (q : v ∈ zone (32*c)) :
    ‖F u-F v‖ ≤ 2*M*|u-v| := by
  have h (x y : ℂ) (a : x ∈ tube c) (b : y ∈ tube c) : ‖F x-F y‖ ≤ 2*M :=
    (norm_sub_le ..).trans ((add_le_add (g _ a) (g _ b)).trans_eq (two_mul _).symm)
  by_cases s : |u-v| < 1
  · have t : Set.MapsTo F (Metric.ball (v:ℂ) 1) (Metric.closedBall (F v) (2*M)) :=
      fun x i => Metric.mem_closedBall.mpr (by
        rw [dist_eq_norm]
        exact h x v (in_tube q i) (near_tube q))
    have k : dist (u:ℂ) v = |u-v| := by rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have l := Complex.dist_le_div_mul_dist_of_mapsTo_ball (d.mono (in_tube q)) t
      (z:=(u:ℂ)) (Metric.mem_ball.mpr (k.trans_lt s))
    rwa [k,div_one,dist_eq_norm] at l
  have e := h u v (near_tube p) (near_tube q)
  exact e.trans (le_mul_of_one_le_right ((norm_nonneg _).trans e) (le_of_not_gt s))

theorem mob_diff (d : ∀ S, DifferentiableOn ℂ (fun z => f z S) (tube c)) (C : Finset V) :
    DifferentiableOn ℂ (fun z => mob (f z) C) (tube c) := by
  unfold mob
  exact DifferentiableOn.fun_sum fun S _ => (d S).const_mul _

end Fold
end HH
