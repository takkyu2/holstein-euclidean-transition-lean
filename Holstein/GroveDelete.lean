module

public import Holstein.GroveWell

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

theorem Result.entrance (J : Glow.Field d L) :
    potential k V J 0 ≤ Wave.base k J + totalCost V 0 := by
  have e := (r₀.even.drift_of k 0 J).reduce_of (axes d L) 0
  rw [neg_zero] at e
  have t : reduce (axes d L) (drift k 0 J V) 0 +
      reduce (axes d L) (drift k 0 (-J) V) 0 - 2*totalCost V 0 ≤ k*‖J‖^2 := by
    refine transmit_upper (r₀.stable.motion (space_joint _) axes_good 0 J)
      (r₀.stable.motion (space_joint _) axes_good 0 (-J)) r₀.ready (fun x => ?_) _
    simp only [drift,Wave.base,add_zero,inner_neg_left,norm_neg]
    exact le_of_eq (by ring)
  rw [e] at t
  unfold potential Wave.base
  linarith only [t]

theorem Result.floor (e : J ∈ spanOn (foot M)) :
    stream k U 1 0 p 0 0 ≤ ENNReal.ofReal (exp (Wave.base k J))*stream k U 1 0 p 0 J := by
  rw [r₀.volume,r₀.forced e,add_zero,flux,flux,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  apply ENNReal.ofReal_le_ofReal
  rw [exp_le_exp];linarith only [r₀.entrance J]

end Grove
end HH
