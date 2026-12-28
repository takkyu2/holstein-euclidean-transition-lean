module

public import Holstein.TrunkPair

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r s D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable [NeZero L] {i j : Fin d} {F : Glow.Field d L} {q : Loop.Tile d L ℤ}

def neutral (q : Loop.Tile d L ℤ) (A : Finset (Sites d L)) :=
  d = 2 → ∀ i j, ∑ x ∈ A, q i j x = 0

theorem trace_ring (t : Loop.encodes F q) (w : Loop.marks q ⊆ X)
    (a : z ∈ A) (f : diam A ≤ r) (g : isolated X A D) (e : 4*r < D) (i j : Fin d) :
    line z r F j i - line z r F i j = r * Arc.step (∑ x ∈ A, q i j x) := by
  rw [← adjoint]
  have h : (∑ x, (plateau z r x:ℝ)*Glow.curl F x i j) =
      ∑ x ∈ A, (plateau z r x:ℝ)*Glow.curl F x i j := by
    refine (sum_subset (subset_univ _) fun x _ b => ?_).symm
    by_cases u : x ∈ Loop.marks q
    · have j := g z a x (w u) b
      rw [Loop.reverse] at j
      rw [show plateau z r x = 0 by unfold plateau;omega,Nat.cast_zero,zero_mul]
    rw [t,Loop.zero_off u];simp [Arc.step]
  rw [h]
  have k (x : Sites d L) (i : x ∈ A) : plateau z r x = r := by
    have := dist_le i a
    unfold plateau;omega
  rw [show (∑ x ∈ A, (plateau z r x:ℝ)*Glow.curl F x i j) =
      ∑ x ∈ A, (r:ℝ)*Arc.step (q i j x) from sum_congr rfl fun x y => by rw [k x y,t]]
  simp only [← mul_sum,Arc.step,Int.cast_sum,← sum_mul]

theorem circulation (t : Loop.encodes F q) (w : Loop.marks q ⊆ X)
    (a : z ∈ A) (f : diam A ≤ r) (g : isolated X A D) (e : 4*r < D)
    (u : ∑ x ∈ A, q i j x ≠ 0) :
    16*(r:ℝ)^2 ≤ (line z r F j i-line z r F i j)^2 := by
  have h := Loop.instant (∑ x ∈ A, q i j x)
  have v : 1 ≤ ((∑ x ∈ A, q i j x).natAbs:ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr u
  rw [trace_ring t w a f g e,mul_pow,mul_comm 16]
  exact mul_le_mul_of_nonneg_left (by linarith only [h,v]) (sq_nonneg _)

end Trunk
end HH
