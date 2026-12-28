module

public import Holstein.Ruling

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Macro Wall Wall.Model Tri

variable {d m N : ℕ} [NeZero m] {c H x y k u t q z : ℝ} {s : Cell.Spin}

def DensityStep (d m : ℕ) [NeZero m] (c t μ z v : ℝ) :=
  ∃ a b, HasDerivWithinAt (bulk d m t (beta c m t)) a (Set.Iio μ) μ ∧
    HasDerivWithinAt (bulk d m t (beta c m t)) b (Set.Ioi μ) μ ∧
    0 ≤ a ∧ b ≤ 1 ∧ |a-z| ≤ 2*tolerance c ∧ |b-v| ≤ 2*tolerance c ∧
    799/1000 ≤ b-a ∧
    (∀ w < μ, ∀ᶠ n in atTop, rho d m t (beta c m t) w n < 1/1000) ∧
    (∀ w > μ, ∀ᶠ n in atTop, 799/1000 < rho d m t (beta c m t) w n)

theorem latent (p : Meeting c H x y s) (hc : 1000000 ≤ c) (ht : 0 < t) (hb : 1 ≤ beta c m t)
    (j : u ∈ Wall.Model.middle (32*c)) (v : 0 < atTilt m c k t (jump x y s) u)
    (r : Ridge (residual d m c k t (jump x y s) (zc x y)) (32*c) u
      (tolerance c + tolerance c) 0) :
    DensityStep d m c t (atTilt m c k t (jump x y s) u) (zc x y) s.1 := by
  obtain ⟨a,b,l,q,_⟩ := side_derivatives d m t hb (atTilt m c k t (jump x y s) u)
  have h : 0 < jump x y s := by linarith [p.q_bound.1]
  have f := rises (k:=k) m ht h p.cpos
  have i : 0 ≤ 32*c := by linarith
  have A := r.left i j (convert_deriv ht h p.cpos l (fun _ h => f (show _ < u from h)))
  have B := r.right i j (convert_deriv ht h p.cpos q (fun _ h => f (show u < _ from h)))
  have ai : |a-zc x y| ≤ 2*tolerance c := by
    rw [abs_div,abs_of_pos h,div_le_iff₀ h,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at A
    linarith only [A,mul_le_mul_of_nonneg_left (show jump x y s ≤ 2 by linarith [p.q_bound.2])
      (allowed hc).1.le]
  have bi : |b-s.1| ≤ 2*tolerance c := by
    rw [div_sub' h.ne',mul_one,show 2*(b-zc x y)-jump x y s = 2*(b-s.1) by unfold jump;ring,
      abs_div,abs_of_pos h,div_le_iff₀ h,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at B
    linarith only [B,mul_le_mul_of_nonneg_left (show jump x y s ≤ 2 by linarith [p.q_bound.2])
      (allowed hc).1.le]
  obtain ⟨m₁,m₂⟩ := side_at_positive d m t hb v l q
  have w := p.q_bound.1
  unfold jump at w
  have j₀ : 799/1000 ≤ b-a := by
    linarith only [w,(abs_le.mp ai).2,(abs_le.mp bi).1,(allowed hc).2]
  exact ⟨a,b,l,q,m₁,m₂,ai,bi,j₀,(left_iff d m t hb l a).mp le_rfl _
    (by linarith only [(abs_le.mp ai).2,p.zc_bound.2,(allowed hc).2]),
    (right_iff d m t hb q b).mp le_rfl _
      (by linarith only [p.zc_bound.1,w,(abs_le.mp bi).1,(allowed hc).2])⟩

end Z8
end HH
