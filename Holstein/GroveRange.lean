module

public import Holstein.GroveCone

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Grove

open scoped ENNReal
open Period Z8 Wave Glow Globe
variable {d L r R N : ℕ} {x y z : Sites d L} {i j : Fin d}
    {A B C D : Finset (Roads d L)} {S T : Finset (Finset (Roads d L))}
    {U V : Glow.Field d L → ℝ} {F G H : Glow.Field d L}
    {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}
    {l o : List (Sites d L)} {k m δ s t : ℝ}
variable [NeZero L] {M M' : Finset (Sites d L)}

def radius (r n : ℕ) := 2^(36*n)*r

theorem radius_zero (r : ℕ) : radius r 0 = r := by simp [radius]

theorem radius_mono {n : ℕ} (r : ℕ) (h : n ≤ N) : radius r n ≤ radius r N :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h))

theorem radius_ge (r n : ℕ) : r ≤ radius r n := by
  simpa only [radius_zero] using radius_mono r (Nat.zero_le n)

theorem radius_step (r n : ℕ) : radius r (n+1) = 2^36*radius r n := by
  rw [radius,radius,Nat.mul_succ,add_comm,pow_add,mul_assoc]

theorem radius_buffer (u : 1 ≤ r) (n : ℕ) :
    zoom*(2*radius r n)+2 ≤ radius r (n+1) ∧
    4*(zoom*(2*radius r n)+1) ≤ radius r (n+1) := by
  have := radius_ge r n
  rw [radius_step]
  norm_num [zoom]
  omega

theorem wide (u : 1 ≤ r) (n : ℕ) (q : ∀ x, x ∈ l ↔ sep x z < radius r (n+1)) :
    Buffer z (2*radius r n) (poles l) (close S (box z (radius r (n+1)))) := by
  have t := (radius_buffer u n).1
  refine ⟨(box_up _ t).trans (within _ _),fun x h => pole_in ((q x).2 ?_)⟩
  omega

end Grove
end HH
