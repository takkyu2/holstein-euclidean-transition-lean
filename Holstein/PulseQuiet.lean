module

public import Holstein.WeakPulse
public import Holstein.PulseModes

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard

open Macro Tri Wall Wall.Model
variable {d m : ℕ} [NeZero m] {c t k u v q z a b : ℝ}
variable {D : Junction}
open Period Product
variable {L : ℕ} [NeZero L]


def Quiet (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∀ (F : ∀ n, Roads d (phaseIndex n+3) → ℝ) (r : ℕ → ℝ) (p : ℝ), 0 < p →
    Tendsto r atTop (𝓝 0) →
    (∀ᶠ n in atTop, Ward.Flat (F n) (r n) ∧
      p * (↑(phaseIndex n+3:ℕ):ℝ)^d ≤ intensity (F n)) →
    Tendsto (fun n => ratio m c t k (F n)) atTop (𝓝 0)

theorem toll_zero : Tendsto (fun n => Ward.toll (phaseIndex n+3)) atTop (𝓝 0) := by
  have h := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp
    ((tendsto_add_atTop_nat 3).comp phase_large)
  have b := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (h.atTop_div_const (by norm_num : (0:ℝ)<32)))).const_mul 4
  simpa only [Function.comp_def,mul_zero,Ward.toll,neg_div] using b

theorem Weak.quiet (w : Weak d m c t k) : Quiet d m c t k := by
  obtain ⟨A,a,b⟩ := w
  intro F r p l f g
  have h := (((f.add toll_zero).const_mul A).div_const p)
  rw [add_zero,mul_zero,zero_div] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [g,b] with n e y
  have z : 0 < (↑(phaseIndex n+3:ℕ):ℝ)^d := by positivity
  have j := (mul_pos l z).trans_le e.2
  rw [Real.norm_eq_abs,ratio,abs_div,abs_of_pos j,div_le_iff₀ j]
  refine (y _ _ e.1).trans ?_
  have i := e.1.1
  have h : 0 ≤ A * (r n + Ward.toll (phaseIndex n+3)) := by unfold Ward.toll;positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e.2 (div_nonneg h l.le))
  exact le_of_eq (by field_simp)

end Z8
end HH
