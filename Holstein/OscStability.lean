module

public import Holstein.OscDifference
public import Holstein.OscUniform

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Osc

open Heat Flow Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ C r : ℝ} {U : Op (Basis X K)}
    {A : ∀ k, Op (Basis X k)}

theorem abs_mean {I : Type} [Fintype I] [Nonempty I] (A U : Op I) (β : ℝ) (g : I → ℝ) :
    |Heat.average A U β g| ≤ Heat.average A U β (fun i => |g i|) := by
  refine (abs_sum_le_sum_abs ..).trans_eq ?_
  exact sum_congr rfl fun _ _ => by rw [abs_mul,abs_of_pos (prob_pos ..)]

variable [Nonempty X] {R : ∀ k, Op (Basis X k)}

theorem close_means (a : Linear A C) (h : 1 ≤ r) (b : Budget w D)
    (p : 2 ≤ β) (f : ∀ k, Frame w t (R k)) (μ : ℝ) (k : ℕ) :
    r * |intensityAt w t μ β R A k - intensityAt w t μ β R (clipped A (r^2)) k| ≤
      C*(4*allowance X D t μ + (16/β)*vol X + 1) + 4*C*second X D t μ β := by
  rw [intensityAt,intensityAt,← av_sub]
  refine (mul_le_mul_of_nonneg_left (abs_mean ..) (by linarith : 0 ≤ r)).trans ?_
  rw [← av_scale]
  have g := (f k).eigen μ
  refine (av_le _ _ _ (fun i => compare_vectors a h (R k i) (g.1.mass_eq i))).trans ?_
  rw [av_add,av_scale,av_scale,av_add,av_const]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (heat_cost b g p) le_rfl) a.pos.le)
    (mul_le_mul_of_nonneg_left (heat_second b g p) (by linarith [a.pos]))

end Osc
end HH
