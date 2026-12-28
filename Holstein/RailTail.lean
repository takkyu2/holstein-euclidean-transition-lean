module

public import Holstein.RailCool

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Rail

open scoped ENNReal
open Period Z8 Wave Glow Grove Trunk
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L} {i j : Fin d}
    {a r k s t : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}

theorem half_exp : pos (1/2) ≤ 2 := by
  have e := add_one_le_exp (-(1/2))
  rw [exp_neg] at e
  have a : exp (1/2) ≤ 2 := by
    have t : 1/2 ≤ (exp (1/2))⁻¹ := by linarith only [e]
    rw [one_div,inv_le_inv₀ (by norm_num) (exp_pos _)] at t
    simpa only [one_div] using t
  unfold pos
  exact (ENNReal.ofReal_le_ofReal a).trans (by norm_num)

theorem gain_nn (h : 0 ≤ k) (D : Glow.Field d L) : 0 ≤ Grove.gain k D :=
  mul_nonneg (by linarith) (sq_nonneg _)

theorem tail_bound (h : Cool b k) (p : Probe k D)
    (f : cut (flat univ) H = H) (g : 16 ≤ ‖H‖^2) (y : t ≤ 1) :
    ENNReal.ofReal (factor k H 0)*pos (t/2-Grove.gain k (D+H)) ≤
      pos (-(Trunk.rate b)-‖H‖^2) := by
  have a := offset_bound (J:=0) b h.lo p.1 f
  rw [sub_zero,norm_zero] at a
  have r : (b:ℝ)+1 ≤ Trunk.rate b := by
    unfold Trunk.rate;linarith only [Nat.cast_nonneg (α:=ℝ) b]
  have u := mul_nonneg (sub_nonneg.mpr (rate_min b)) (sub_nonneg.mpr g)
  refine (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (factor_bound h H 0)) bot_le).trans ?_
  change pos _ * pos _ ≤ _
  rw [← pos_add,norm_zero]
  exact pos_mono (by linarith only [a,r,u,g,rate_min b,y])

end Rail
end HH
