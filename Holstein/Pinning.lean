module

public import Holstein.QuantumCell

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


abbrev Point := Cell.Spin × Cell.Spin
def states : Set Point := {A : Cell.Spin | Cell.Valid A} ×ˢ {B : Cell.Spin | Cell.Valid B}
def point {X : Type} [Fintype X] [DecidableEq X] (i : Double X) : Point :=
  (bloch i.1,bloch i.2)
def observe (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) (g : Point → ℝ) :=
  onGrid (X:=X) c h (fun i => g (point i))

theorem states_compact : IsCompact states := Cell.disk_compact.prod Cell.disk_compact

variable {c k : ℝ} {A B : Cell.Spin} {h : ℕ → ℝ} {g : Point → ℝ}

theorem separate (m : Cell.Minimizes Δ c k A B) (u : Continuous g)
    (w : ∀ a b, Cell.Minimizes Δ c k a b → g (a,b) = 0)
    {ε : ℝ} (e : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b, Cell.Valid a → Cell.Valid b →
    |g (a,b)| ≤ ε + C * (Cell.freeCell Δ c k a b - Cell.freeCell Δ c k A B) := by
  let D := states ∩ {x | ε ≤ |g x|}
  have d : IsCompact D := states_compact.inter_right (isClosed_le continuous_const u.abs)
  by_cases z : Set.Nonempty D
  · obtain ⟨⟨a,b⟩,⟨⟨p,q⟩,r⟩,f⟩ := d.exists_isMinOn z (Cell.free_cont Δ c k).continuousOn
    have t : Cell.freeCell Δ c k A B < Cell.freeCell Δ c k a b := by
      refine lt_of_le_of_ne (m.2.2 a b p q) ?_
      intro l
      have j := w a b ⟨p,q,fun x y i j => l ▸ m.2.2 x y i j⟩
      change ε ≤ |g (a,b)| at r
      rw [j,abs_zero] at r
      exact e.not_ge r
    obtain ⟨v,_,vmax⟩ := states_compact.exists_isMaxOn ⟨(A,B),m.1,m.2.1⟩ u.abs.continuousOn
    have a₀ := sub_pos.mpr t
    refine ⟨|g v| / (Cell.freeCell Δ c k a b - Cell.freeCell Δ c k A B),
      by positivity,fun x y p' q' => ?_⟩
    rcases le_total ε |g (x,y)| with j|j
    · have l : Cell.freeCell Δ c k a b ≤ Cell.freeCell Δ c k x y :=
        f (a:=(x,y)) ⟨⟨p',q'⟩,j⟩
      apply le_add_of_nonneg_of_le e.le
      refine le_trans (vmax (a:=(x,y)) ⟨p',q'⟩) ?_
      rw [div_mul_eq_mul_div,le_div_iff₀ a₀]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right l _) (abs_nonneg _)
    exact j.trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (sub_nonneg.mpr (m.2.2 _ _ p' q'))))
  refine ⟨0,le_rfl,fun x y a b => ?_⟩
  rw [zero_mul,add_zero]
  exact (lt_of_not_ge (fun u => z ⟨(x,y),⟨a,b⟩,u⟩)).le

end Macro
end HH
