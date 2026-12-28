module

public import Holstein.SpreadStream
public import Holstein.LoopGauge

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Spread

open Period Z8 Loop
variable {L n : ℕ} [NeZero L] {z x y : Sites 2 L} {F : Glow.Field 2 L}
variable {q : Tile 2 L ℤ} {e : Sites 2 L → ℝ}

theorem smooth (b : 2*(4*2^n+1)+1 < L) (w : Closed q)
    (s : wraps z (2^n) q) (t : net (q 0 1) = 0) :
    ∃ f, (∀ x, 4*2^n+1 < sep x z → f x = 0) ∧
      ‖lift (piece z (2^n) q) - Glow.grad f‖ ≤ (Loop.bulk q:ℝ)*(2*π)*(8+4*n) := by
  have p : 2*2^n+1 < L := by omega
  have c : C (piece z (2^n) q) = q := sweep_two w t
  have e := encodes_lift (piece z (2^n) q)
  rw [c] at e
  obtain ⟨F,h,l,y⟩ := stream (by omega : 2*2^n<L) w s t
  obtain ⟨f,g,u⟩ := small_gauge (by decide) b
    ((piece_held w s p).expand (by omega)) y e h
  exact ⟨f,u,by rw [← g,sub_sub_cancel];exact l⟩

end Spread
end HH
