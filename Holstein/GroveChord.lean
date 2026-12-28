module

public import Holstein.GroveBulk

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
variable {u v w : ℝ} {C₀ : Finset (Roads d L)}
variable {a c : Token d L} {p q : List (Token d L)} {O : Glow.Field d L → ℝ≥0∞}
variable {Q : Glow.Field d L → ℝ} (r₀ : Result M p u k P U S Q V)
include r₀

theorem Result.low (v : Glow.Field d L) :
    Wave.lower (totalCost V) v ((k-k/16)*‖cut (flat univ) v‖^2-Q v) := by
  rw [← axes_space]
  refine descend r₀.ready fun w g x => le_trans ?_ (r₀.stable.lo _ x)
  rw [r₀.stable.valid.same _ _ (space_joint S g)]
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (cut_min _ _ g) 2) r₀.stable.strong.le) le_rfl

theorem Result.high (v : Glow.Field d L) :
    upper (totalCost V) v ((k+k/16)*‖v‖^2) :=
  ascend r₀.ready (r₀.stable.hi _)

theorem Result.drop (x : Glow.Field d L) (e : x ∈ joint S) :
    (k-k/16)/2*‖cut (flat univ) x‖^2 ≤ totalCost V x-totalCost V 0 := by
  have w : Twin (totalCost V) (totalCost V) := r₀.even.reduce_of _
  have t := r₀.low x 0
  rw [chord,zero_add,zero_sub,w x,r₀.stable.valid.off e] at t
  linarith only [t]

theorem Result.rise (x : Glow.Field d L) :
    totalCost V x-totalCost V 0 ≤ (k+k/16)/2*‖x‖^2 := by
  have w : Twin (totalCost V) (totalCost V) := r₀.even.reduce_of _
  have t := r₀.high x 0
  rw [chord,zero_add,zero_sub,w x] at t
  linarith only [t]

theorem Result.uniform (x v : Glow.Field d L) :
    (k-k/16)*‖cut (flat univ) v‖^2-(P v+taxes u p v) ≤ chord (totalCost V) x v :=
  (sub_le_sub (le_refl _) (r₀.bound v)).trans (r₀.low v x)

end Grove
end HH
