module

public import Holstein.OscMoment

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Osc

open Heat Flow Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ C r : ℝ} {U : Op (Basis X K)}
    {A : ∀ k, Op (Basis X k)}

/-- Consistent finite sections with quadratic form bounded by the atomic Hamiltonian. -/
structure Linear (A : ∀ k, Op (Basis X k)) (C : ℝ) : Prop where
  pos : 0 < C
  same : ∀ ⦃k l⦄ (h : k ≤ l) (s t : Basis X k), A l (grow h s) (grow h t) = A k s t
  bound : ∀ k (v : Vec (Basis X k)), mass (A k *ᵥ v) ≤ C*(cost v + mass v)

def keep (X : Type) [Fintype X] [DecidableEq X] (r : ℝ) (k : ℕ) : Op (Basis X k) :=
  diagonal (fun s => if energy s ≤ r then 1 else 0)

def clipped (A : ∀ k, Op (Basis X k)) (r : ℝ) (k : ℕ) := A k * keep X r k

theorem filter_cost (h : 0 ≤ r) (v : Vec (Basis X K)) :
    cost (keep X r K *ᵥ v) + mass (keep X r K *ᵥ v) ≤ (r+1) * mass v := by
  rw [cost_formula,mass,mass,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [keep,mulVec_diagonal]
  split
  · next t =>
      rw [one_mul,add_mul,one_mul,mul_comm _ ((v i)^2)]
      exact add_le_add (mul_le_mul_of_nonneg_left t (sq_nonneg _)) le_rfl
  · simp;positivity

theorem filter_tail (h : 1 ≤ r) (v : Vec (Basis X K)) :
    r*(cost (v-keep X r K *ᵥ v) + mass (v-keep X r K *ᵥ v)) ≤ 2*squareEnergy v := by
  rw [cost_formula,mass,square_formula,← sum_add_distrib,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply,keep,mulVec_diagonal]
  change r*((_ - _ * _)^2 * energy i + (_ - _ * _)^2) ≤ _
  split
  · simp;positivity
  · next t =>
      rw [zero_mul,sub_zero]
      have a : energy i ≥ r := (lt_of_not_ge t).le
      have y : r*(energy i+1) ≤ 2*energy i^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left y (sq_nonneg (v i))]

end Osc
end HH
