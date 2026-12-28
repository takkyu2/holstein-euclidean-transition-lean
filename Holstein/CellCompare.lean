module

public import Holstein.RemoveLinks
public import Holstein.CenterLaw

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Flow Heat Macro

variable {d m L : ℕ} [NeZero m] [NeZero L] {β t h c : ℝ}

def fee (d : ℕ) (c : ℝ) := 1 + 12*c*d/J

def perCell (d m : ℕ) [NeZero m] (c t h : ℝ) (n : ℕ) :=
  2*m*beta c m t * press d m t (beta c m t) (field m t h) n

def perBulk (d m : ℕ) [NeZero m] (c t h : ℝ) :=
  2*m*beta c m t * bulk d m t (beta c m t) (field m t h)

theorem perCell_limit (d m : ℕ) [NeZero m] (t h : ℝ) (hb : 1 ≤ beta c m t) :
    Tendsto (perCell d m c t h) atTop (𝓝 (perBulk d m c t h)) :=
  (thermodynamic_limit d m hb t _).const_mul _

theorem compare_cell (d m : ℕ) [NeZero m] (hc : 1 ≤ c) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 4 ≤ beta c m t ∧ ∀ h, |h| ≤ Δ → ∀ n : ℕ,
      |perCell d m c t h n - Macro.pressure (Fin m) c h| ≤ fee d c := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have p := mul_pos (by norm_num : (0:ℝ)<2) hm
  have j := J_pos
  have l := div_pos (zero_lt_one.trans_le hc) (mul_pos hm j)
  filter_upwards [scale_law d m hc _ (one_div_pos.mpr p)] with t q
  refine ⟨q.1,fun h w n => ?_⟩
  have a := Layer.links_price d m (show 3 ≤ n+3 by omega) (m*J*h) l
  have k := abs_sub_le _ _ _ |>.trans (add_le_add (q.2 h w n).le a)
  replace k := mul_le_mul_of_nonneg_left k p.le
  rw [← abs_of_pos p,← abs_mul,mul_sub,abs_of_pos p,mul_div_cancel₀ _ p.ne'] at k
  rw [perCell,mul_assoc,Macro.pressure_eq,spinBeta,show size (Fin m) = m by simp [size]]
  refine k.trans_eq ?_
  rw [fee]
  field_simp
  ring

theorem compare_bulk (d m : ℕ) [NeZero m] (hc : 1 ≤ c) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 4 ≤ beta c m t ∧ ∀ h, |h| ≤ Δ →
      |perBulk d m c t h - Macro.pressure (Fin m) c h| ≤ fee d c := by
  filter_upwards [compare_cell d m hc] with t p
  exact ⟨p.1,fun h w => le_of_tendsto
    ((perCell_limit d m t h (by linarith [p.1] : 1 ≤ beta c m t)).sub_const _).abs
    (Eventually.of_forall (p.2 h w))⟩

end Z8
end HH
