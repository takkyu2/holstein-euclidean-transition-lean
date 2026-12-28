module

public import Holstein.TrialBand

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Schur

open Word Matrix Flow Heat

variable {A Y : Type} {I : A → Type} [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    [Fintype Y] {l : Filter A}
    {L : ∀ a, Layer (I a) Y} {t : A → ℝ} {D b M : ℝ} {H : Op Y}


variable (p : ∀ a, Gap (L a) D) (u : Tendsto t l (𝓝[>] 0)) {v : Vec Y} (w : mass v = 1)
include p u w

theorem trial_fee :
    Tendsto (fun a => (t a)^2*mass (excite (L a) v)) l (𝓝 0) := by
  have g := ((u.mono_right nhdsWithin_le_nhds).pow 2).mul_const (4*D^2)
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at g
  refine squeeze g (Eventually.of_forall fun a => ?_)
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (mass_nonneg _))]
  exact mul_le_mul_of_nonneg_left (by simpa [w] using excite_bound (p a) v) (sq_nonneg _)

theorem new_length :
    Tendsto (fun a => mass (raisedTrial (L a) (t a) v)) l (𝓝 1) := by
  have g := (trial_fee p u w).const_add 1
  rw [add_zero] at g
  exact g.congr (fun a => by rw [trial_mass (p a),w])

theorem small_move :
    Tendsto (fun a => len (raisedTrial (L a) (t a) v - spread (L a).e v)) l (𝓝 0) := by
  have g := (trial_fee p u w).sqrt
  rw [Real.sqrt_zero] at g
  exact g.congr (fun a => by rw [raisedTrial,add_sub_cancel_left,len,mass_scale])

theorem new_level (e : Tendsto (fun a => effective (L a)) l (𝓝 H)) :
    Tendsto (fun a => ev (raisedTrial (L a) (t a) v) (hamAt (L a) (t a))/(t a)^2) l
      (𝓝 (ev v H)) := by
  have c : Continuous (fun U : Op Y => ev v U) := by
    simp only [ev,mulVec,dotProduct]
    fun_prop
  have f := (c.tendsto _).comp e
  have z := u.mono_right nhdsWithin_le_nhds
  have y := z.mul_const (8*D^3)
  rw [zero_mul] at y
  refine (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
  have r := f.sub_const (ev v H)
  rw [sub_self] at r
  have j := y.add r.abs
  rw [abs_zero,add_zero] at j
  apply squeeze j
  filter_upwards [u.eventually eventually_mem_nhdsWithin,z.eventually_le_const zero_lt_one] with a g l
  rw [Real.norm_eq_abs,abs_abs]
  exact (abs_sub_le _ (ev v (effective (L a))) _).trans
    (add_le_add (trial_estimate (p a) w g l) le_rfl)

end Schur
end HH
