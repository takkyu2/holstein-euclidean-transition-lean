module

public import Holstein.Dial

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}
variable {d N L : ℕ} [NeZero L] [NeZero N]

abbrev Config (d N L : ℕ) := Z8.Box d L → Spin N
abbrev Correction (d N L : ℕ) := ℝ → Config d N L → ℝ
def tolerance (c : ℝ) := exp (-(c/10/2))

def ensemble (p : Meeting c H x y s) (E : Correction d N L) (u : ℝ) :
    Model (Z8.Box d L) (Spin N) where
  dirs := axes d L
  col := Prod.fst
  site z := u*signal (z 0).1 + E u z
  cost i j := penalty c x y s (gap i j) i.1 j.1
  nonneg _ _ := cost_nn p _ _ _

structure Small (c : ℝ) (E : Correction d N L) : Prop where
  norm : ∀ u ∈ zone (32*c), ∀ z, |E u z| ≤ 1
  diff : ∀ u ∈ zone (32*c), ∀ v ∈ zone (32*c), ∀ z, |E u z - E v z| ≤ tolerance c*|u-v|
  rotate : ∀ u ∈ zone (32*c), ∀ z, E u (turn N ∘ z) = E u z
  reflect : ∀ u ∈ zone (32*c), ∀ z, E u (flip N ∘ z) = E u z
  border : ∀ u ∈ zone (32*c), ∀ (D : Finset (Z8.Box d L)) z w, Same D z w →
    (∑ i ∈ D, E u (shiftSite i z)) ≤ (∑ i ∈ D, E u (shiftSite i w)) +
      ((univ ×ˢ axes d L).filter fun e => ¬(e.1 ∈ D ↔ dst e ∈ D)).card

theorem allowed (hc : 1000000 ≤ c) : 0 < tolerance c ∧ tolerance c ≤ 1/5000 := by
  refine ⟨exp_pos _,?_⟩
  rw [tolerance,exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [add_one_le_exp (c/10/2)]

theorem empty (c : ℝ) (d N L : ℕ) [NeZero N] [NeZero L] :
    Small c (fun _ _ => 0 : Correction d N L) := by
  refine ⟨fun _ _ _ => by norm_num,fun _ _ _ _ _ => ?_,fun _ _ _ => rfl,fun _ _ _ => rfl,
    fun _ _ _ _ _ _ => by simp⟩
  rw [sub_zero,abs_zero]
  exact mul_nonneg (exp_pos _).le (abs_nonneg _)

end Tri
end HH
