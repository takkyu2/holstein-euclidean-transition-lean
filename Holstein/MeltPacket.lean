module

public import Holstein.MeltSample
public import Holstein.ArcWrap

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Melt

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea
open Mode
variable {τ k x y z : ℝ}

def bit (τ : ℝ) (r : Mode) (x : ℝ) :=
  ∫⁻ y in Arc.band, mark τ r y * line τ r x y false

theorem bit_dry (τ x : ℝ) : bit τ dry x =
    ENNReal.ofReal (2*π) * (Rail.pos (-Arc.rem τ x) * Rail.pos (-Arc.solid τ x)) := by
  simp [bit,mark,line,well,extra,quad,shade,choose,lintegral_const,Arc.band,Real.volume_Ioc,
    show π - -π = 2*π by ring,neg_add_rev,pos_add]
  ac_rfl

theorem bit_wet (τ x : ℝ) : bit τ wet x =
    ENNReal.ofReal (2*π) * (Rail.pos (-Arc.rem τ x) *
      ENNReal.ofReal (∫ y in Arc.band, Arc.tail τ y * exp (-Arc.wet τ y x))) := by
  rw [ofReal_integral_eq_lintegral_ofReal (Arc.tail_int τ x)
    (Eventually.of_forall fun y => mul_nonneg (Arc.tail_nonneg _ y) (exp_pos _).le),
    ← lintegral_const_mul' (Rail.pos (-Arc.rem τ x)) _ (by exact ENNReal.ofReal_ne_top),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  have e : -(well τ wet x - Arc.strength τ*(shade wet false y*x) + quad τ (shade wet false y)) =
      -Arc.rem τ x + -Arc.wet τ y x := by
    simp [well,quad,extra,shade,choose,Arc.wet]
    ring
  rw [line,e,pos_add,mark,ite_eq_left rfl,ENNReal.ofReal_mul (show 0 ≤ 2*π by positivity),
    ENNReal.ofReal_mul (Arc.tail_nonneg _ _)]
  unfold Rail.pos
  ac_rfl

theorem packet (τ x : ℝ) :
    bit τ dry x + bit τ wet x = ENNReal.ofReal (2*π) * ENNReal.ofReal (Arc.weight τ x) := by
  rw [bit_dry,bit_wet,← mul_add,← mul_add,Arc.weight,Arc.packet,
    ENNReal.ofReal_mul (exp_pos _).le,ENNReal.ofReal_add (exp_pos _).le
      (integral_nonneg (fun y => mul_nonneg (Arc.tail_nonneg _ y) (exp_pos _).le))]
  rfl

end Melt
end HH
