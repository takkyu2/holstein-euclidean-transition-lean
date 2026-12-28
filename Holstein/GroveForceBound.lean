module

public import Holstein.GroveForce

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
variable {J : Glow.Field d L}
variable {Q : Glow.Field d L → ℝ} (r₀ : Result M p u k P U S Q V)
include r₀

def rebate (k : ℝ) (J H v : Glow.Field d L) (w : ℝ) :=
  w/2 + 75*k*(‖H‖^2+‖J‖^2)*(3*k*‖v‖^2+w)

def gain (k : ℝ) (v : Glow.Field d L) := (k-k/16)/2*‖cut (flat univ) v‖^2

def partition (k : ℝ) (U : Glow.Field d L → ℝ) (p : List (Token d L))
    (H J v : Glow.Field d L) := (stream k U 1 v p H J).toReal

theorem Result.ratio (e : J ∈ spanOn (foot M)) (h : H ∈ joint S) (v : Glow.Field d L) :
    (1+gain k v-rebate k J H v (P v+taxes u p v)) *
        (partition k U p H J v+partition k U p H J (-v)) ≤
      2*partition k U p H J 0 := by
  simp only [partition,r₀.real e,add_zero,← sub_eq_add_neg]
  have g := r₀.stable.stir_skew (space_joint S) axes_good r₀.even h J v
  have y : 0 ≤ k := by linarith only [r₀.stable.strong]
  have w := mul_le_mul_of_nonneg_left (add_le_add_right (r₀.bound v) (3*k*‖v‖^2))
    (show 0 ≤ 75*k*(‖H‖^2+‖J‖^2) by positivity)
  have b := r₀.curve J v H
  unfold chord at b
  have a := Wave.ratio b (g.trans w)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) a
  unfold gain rebate
  linarith only [r₀.bound v]

end Grove
end HH
