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

theorem shift_bound (h : 2 ≤ Arc.strength τ) (x : ℝ) :
    ∑' n : ℤ, Rail.pos (-quad τ (x-Arc.step n)) ≤ Rail.pos 3 := by
  obtain ⟨z,a⟩ := almost_min (fun n => (x-Arc.step n)^2) (fun _ => sq_nonneg _)
  let E : ℤ ≃ ℤ := Equiv.subRight z
  have t (n : ℤ) : Rail.pos (-quad τ (x-Arc.step n)) ≤
      Rail.pos 1 * Rail.pos (-((E n).natAbs:ℝ)) := by
    have u := Loop.instant (E n)
    rw [show Arc.step (E n) = (x-Arc.step z)-(x-Arc.step n) by
      change Arc.step (n-z) = _
      simp only [Arc.step,Int.cast_sub]
      ring] at u
    rw [← pos_add]
    apply Rail.pos_mono
    unfold quad
    linarith only [u,a n,sq_nonneg ((x-Arc.step z)+(x-Arc.step n)),
      mul_le_mul_of_nonneg_right h (sq_nonneg (x-Arc.step n)),sq_nonneg (x-Arc.step n)]
  refine (tsum_le_tsum t).trans ?_
  rw [ENNReal.tsum_mul_left,E.tsum_eq (fun n => Rail.pos (-(n.natAbs:ℝ)))]
  have e := pos_nat 1
  norm_num at e
  refine (mul_le_mul_of_nonneg_left (sum_int.trans e) bot_le).trans ?_
  rw [← pos_add]
  exact Rail.pos_mono (by norm_num)

theorem fixed_bound (h : 2 ≤ Arc.strength τ) (x : ℝ) :
    mixed τ fixed x ≤ 2 * (ENNReal.ofReal (2*π) * Rail.pos 3) := by
  rw [both_signs]
  have v (n : ℤ) : bit τ fixed (x-Arc.step n) =
      ENNReal.ofReal (2*π) * Rail.pos (-quad τ (x-Arc.step n)) := by
    simp [bit,line,mark,well,extra,shade,choose,quad,Arc.band,lintegral_const,Real.volume_Ioc,
      show π - -π = 2*π by ring,mul_comm]
  change 2 * ∑' n : ℤ, bit τ fixed (x-Arc.step n) ≤ _
  simp_rw [v]
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (shift_bound h _) bot_le) bot_le

end Melt
end HH
