module

public import Holstein.OscSecond
public import Holstein.OscClip

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Osc

open Heat Flow Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ C r : ℝ} {U : Op (Basis X K)}
    {A : ∀ k, Op (Basis X k)}

theorem mass_close {I : Type} [Fintype I] (u v : Vec I) (h : 1 ≤ r) :
    r * |mass u - mass v| ≤ mass u + 2*r^2*mass (u-v) := by
  have c : mass u - mass v = 2*((u-v) ⬝ᵥ u) - mass (u-v) := by
    simp only [mass_dot,sub_dotProduct,dotProduct_sub,dotProduct_comm u v]
    ring
  have a := mul_le_mul_of_nonneg_left (abs_sub (2*((u-v) ⬝ᵥ u)) (mass (u-v)))
    (show 0 ≤ r by linarith)
  rw [abs_mul,abs_of_nonneg (mass_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<2)] at a
  have b := mul_le_mul_of_nonneg_left (cs (u-v) u) (show 0 ≤ r by linarith)
  rw [c]
  have j := sq_nonneg (len u-r*len (u-v))
  rw [sub_sq,mul_pow,len_sq,len_sq] at j
  have y := mul_le_mul_of_nonneg_right (show r ≤ r^2 by nlinarith) (mass_nonneg (u-v))
  linarith only [a,b,j,y]

theorem compare_vectors (a : Linear A C) (h : 1 ≤ r) (v : Vec (Basis X K))
    (u : mass v = 1) :
    r * |mass (A K *ᵥ v) - mass (clipped A (r^2) K *ᵥ v)| ≤
      C*(cost v + 1) + 4*C*squareEnergy v := by
  rw [clipped,← mulVec_mulVec]
  refine (mass_close _ _ h).trans ?_
  rw [← mulVec_sub]
  have g := a.bound K v
  rw [u] at g
  refine add_le_add g ?_
  have y := mul_le_mul_of_nonneg_left (a.bound K (v-keep X (r^2) K *ᵥ v))
    (show 0 ≤ 2*r^2 by positivity)
  have b := mul_le_mul_of_nonneg_left (filter_tail (show 1 ≤ r^2 by nlinarith) v) a.pos.le
  linarith only [y,b]

end Osc
end HH
