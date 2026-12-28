module

public import Holstein.MeltPacket

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Melt

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea
open Mode
variable {τ k x y z : ℝ}

def normal (τ : ℝ) := 2 * ENNReal.ofReal (2*π) * ENNReal.ofReal ((Arc.scale τ)⁻¹)

theorem normal_pos (h : 0 < τ) : 0 < normal τ := by
  have := Arc.scale_pos h
  unfold normal
  positivity

theorem normal_finite (τ : ℝ) : normal τ ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

theorem cosine (h : 0 < τ) (x : ℝ) :
    mixed τ dry x + mixed τ wet x =
      normal τ * Rail.pos (-(τ^2)*Arc.cost x) := by
  have u := Arc.wrap h x
  have g := u.mul_left (Arc.scale τ)⁻¹
  simp only [← mul_assoc,inv_mul_cancel₀ (Arc.scale_pos h).ne',one_mul] at g
  rw [both_signs,both_signs,← mul_add,← tsum_add]
  change 2 * ∑' n : ℤ, (bit τ dry (x-Arc.step n) + bit τ wet (x-Arc.step n)) = _
  simp_rw [packet]
  rw [ENNReal.tsum_mul_left,← ENNReal.ofReal_tsum_of_nonneg
    (fun n => (Arc.weight_pos _ _).le) g.summable,g.tsum_eq,ENNReal.ofReal_mul' (exp_pos _).le]
  unfold normal Rail.pos
  ac_rfl

end Melt
end HH
