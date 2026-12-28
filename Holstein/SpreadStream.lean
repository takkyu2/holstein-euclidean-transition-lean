module

public import Holstein.SpreadSources
public import Holstein.SpreadTurn

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Spread

open Period Z8 Loop
variable {L n : ℕ} [NeZero L] {z x y : Sites 2 L} {F : Glow.Field 2 L}
variable {q : Tile 2 L ℤ} {e : Sites 2 L → ℝ}

theorem encodes_plane (w : Closed q) (h : ∀ x, Glow.curl F x 0 1 = source q x) :
    encodes F q := by
  intro x i j
  have t : C (unpack F) 0 1 x = Arc.step (q 0 1 x) := by rw [Loop.spin,h];rfl
  have e := C_closed (unpack F)
  rw [← Loop.spin]
  fin_cases i <;> fin_cases j
  · rw [e.zero,w.zero];simp [Arc.step]
  · exact t
  · change C (unpack F) 1 0 x = Arc.step (q 1 0 x)
    rw [e.rev 0 1,w.rev 0 1,Pi.neg_apply,Pi.neg_apply,t];simp [Arc.step]
  rw [e.zero,w.zero];simp [Arc.step]

theorem stream (b : 2*2^n < L) (w : Closed q)
    (s : wraps z (2^n) q) (t : net (q 0 1) = 0) :
    ∃ F, encodes F q ∧ ‖F‖ ≤ (Loop.bulk q:ℝ)*(2*π)*(8+4*n) ∧
      ∀ x i, 4*2^n+1 < sep x z → F (x,i) = 0 := by
  obtain ⟨F,g⟩ := distribute b (source q) z fun x h => by
    rw [source,s _ _ _ h];simp [Arc.step]
  refine ⟨corner F,encodes_plane w (fun x => ?_),?_,turn_held (by
    have : 0 < (2:ℕ)^n := by positivity
    omega) g.outside⟩
  · rw [turn_div,g.law,source_net t,zero_smul,Pi.zero_apply,sub_zero]
  rw [turn_norm]
  exact g.bound.trans (mul_le_mul_of_nonneg_right (source_size _) (by positivity))

end Spread
end HH
