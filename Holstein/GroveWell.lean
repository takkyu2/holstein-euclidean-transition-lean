module

public import Holstein.GroveRay
public import Holstein.WaveWell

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

theorem stream_shift (t : ∀ y, flaw k V (y-F) - flaw k U y ≤ s)
    (p : List (Token d L)) (X H J : Glow.Field d L) :
    stream k U 1 X p H J ≤ ENNReal.ofReal (exp s)*stream k V 1 X p (H-F) (J-F) := by
  induction p generalizing H J with
  | nil => exact well_integral t _ _ _ _
  | cons a p ih =>
    rw [stream,stream,mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [sub_add_eq_add_sub,sub_add_eq_add_sub]
    exact ih _ _


variable {Q : Glow.Field d L → ℝ} (r₀ : Result M p u k P U S Q V)
include r₀

theorem Result.outside (h : H ∈ joint S) (v : Glow.Field d L) :
    (k-k/16)/2*‖cut (flat univ) (v+H)‖^2 - (P v+taxes u p v)/2 ≤
      totalCost V (v+H)-totalCost V 0 := by
  have w : Twin (totalCost V) (totalCost V) := r₀.even.reduce_of _
  have t := r₀.low (v+H) 0
  rw [chord,zero_add,zero_sub,w _,r₀.stable.valid.same _ _ h] at t
  linarith only [t,r₀.bound v]

theorem Result.outside_exp (h : H ∈ joint S) (v : Glow.Field d L) :
    stream k U 1 v p H 0 ≤ ENNReal.ofReal (exp ((P v+taxes u p v)/2-gain k (v+H))) *
      stream k U 1 0 p 0 0 := by
  rw [r₀.same,r₀.volume,flux,flux,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  apply ENNReal.ofReal_le_ofReal
  rw [exp_le_exp,gain]
  linarith only [r₀.outside h v]

end Grove
end HH
