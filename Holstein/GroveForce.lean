module

public import Holstein.GroveChord
public import Holstein.WaveModulus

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

def potential (k : ℝ) (V : Glow.Field d L → ℝ) (J : Glow.Field d L) := reduce (axes d L) (drift k 0 J V)

theorem Result.forced (e : J ∈ spanOn (foot M)) (X H : Glow.Field d L) :
    stream k U 1 X p H J = flux (potential k V J) (X+H) := by
  rw [← r₀.eq 1 continuous_const (fun _ => ENNReal.one_ne_top)
    (fun _ _ _ _ _ _ _ => rfl) X H J e,observe,test_const]
  refine Eq.trans (over_orbit (B:=flux (drift k 0 J V)) (y:=X+H) fun z _ => ?_)
    (congrFun (over_flux (r₀.stable.motion (space_joint _) axes_good _ _)) _)
  rw [flux,flux,drift,drift,add_right_comm X z H,add_zero]

theorem Result.real (e : J ∈ spanOn (foot M)) (X H : Glow.Field d L) :
    (stream k U 1 X p H J).toReal = exp (-potential k V J (H+X)) := by
  rw [r₀.forced e,add_comm X H,flux,ENNReal.toReal_ofReal (exp_pos _).le]

theorem Result.curve (J v : Glow.Field d L) :
    Wave.lower (potential k V J) v ((k-k/16)*‖cut (flat univ) v‖^2-Q v) := by
  rw [← axes_space]
  have a := r₀.stable.displace 0 J
  refine descend (r₀.stable.motion (space_joint _) axes_good _ _) fun w g x =>
    le_trans ?_ (a.lo _ x)
  rw [a.valid.same _ _ (space_joint S g)]
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (cut_min _ _ g) 2) a.strong.le) le_rfl

end Grove
end HH
