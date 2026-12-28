module

public import Holstein.AlignedStep

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

theorem straight_line (f : ℕ → ℝ) (n : ℕ) :
    (f n-f 0)^2 ≤ n * ∑ i ∈ range n, (f (i+1)-f i)^2 := by
  have g := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) (fun i => f (i+1)-f i)
  simpa only [one_mul,one_pow,sum_range_sub,sum_const,card_range,nsmul_eq_mul,mul_one] using g

theorem unit_chord (a b : ℝ) :
    (sin a-sin b)^2 + (cos a-cos b)^2 = 2*(1-cos (a-b)) := by
  rw [cos_sub]
  linarith only [sin_sq_add_cos_sq a,sin_sq_add_cos_sq b]

theorem cos_chain (f : ℕ → ℝ) (n : ℕ) :
    1-cos (f n-f 0) ≤ n * ∑ i ∈ range n, (1-cos (f (i+1)-f i)) := by
  have k := add_le_add (straight_line (fun i => sin (f i)) n)
    (straight_line (fun i => cos (f i)) n)
  rw [unit_chord,← mul_add,← sum_add_distrib] at k
  simp_rw [unit_chord,← Finset.mul_sum] at k
  linarith only [k]

def Hike {d L : ℕ} [NeZero L] (f : ℕ → Z8.Box d L) (n : ℕ) :=
  ∀ i < n, ∃ k : Fin d, f (i+1) = f i + Z8.delta k true ∨ f i = f (i+1) + Z8.delta k true

end Tri
end HH
