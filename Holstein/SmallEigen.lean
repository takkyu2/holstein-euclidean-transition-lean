module

public import Holstein.PlanarDecay

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Word Matrix Heat Flow

variable {I : Type} [Fintype I] {M : Op I}

theorem small_ev (s : Mᵀ = M) {r : ℝ} (h : ∀ i, ∑ j, |M i j| ≤ r) (v : Vec I) :
    ev v M ≤ r * mass v := by
  let f (i j : I) := v i^2 * |M i j|
  have k : ∑ i, ∑ j, f i j ≤ r * mass v := by
    unfold mass
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    dsimp only [f]
    rw [← Finset.mul_sum,mul_comm r]
    exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
  have y : ev v M ≤ (∑ i, ∑ j, (f i j + f j i))/2 := by
    rw [le_div_iff₀ (by norm_num)]
    simp only [ev,mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have p : M j i = M i j := congrArg (fun B : Op I => B i j) s
    simp only [f,p]
    have z := le_abs_self (v i * (M i j*v j))
    rw [abs_mul,abs_mul] at z
    nlinarith only [z,mul_nonneg (sq_nonneg (|v i| - |v j|)) (abs_nonneg (M i j)),
      show v i^2 * |M i j| = |v i|^2 * |M i j| by rw [sq_abs],
      show v j^2 * |M i j| = |v j|^2 * |M i j| by rw [sq_abs]]
  simp only [sum_add_distrib] at y
  rw [sum_comm (f:=fun i j => f j i)] at y
  linarith

end Z8
end HH
