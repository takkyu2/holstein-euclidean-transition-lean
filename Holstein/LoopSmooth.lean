module

public import Holstein.LoopShort
public import Holstein.SpreadSmooth

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {u v : Chain d L ℤ} {p : Sites d L → ℤ} {q : Tile d L ℤ}
variable {F : Glow.Field d L} {B : ℝ}

theorem smooth_space (p : 3 ≤ d) (h : 3 ≤ L) (b : 2*(3*bulk q+r)+1 < L)
    (w : Closed q) (s : wraps z r q) :
    ∃ f, (∀ x, 3*bulk q+r < sep x z → f x = 0) ∧
      ‖lift (piece z r q) - Glow.grad f‖ ≤ (bulk q:ℝ)*fee d (3*bulk q) (bulk q) := by
  have u : 2*r+1 < L := by omega
  have c := encodes_lift (piece z r q)
  rw [piece_exact (by omega) w s u (fun e => by omega)] at c
  obtain ⟨F,e,g,j⟩ := short_field p h (by omega : 2*(3*bulk q)+1<L) w s le_rfl
  obtain ⟨f,y,t⟩ := small_gauge (by omega) b ((piece_held w s u).expand (by omega)) g c e
  exact ⟨f,t,by rw [← y,sub_sub_cancel];exact j⟩

def budget (d M n : ℕ) : ℝ :=
  (M:ℝ)*fee d (3*M) M + (M:ℝ)*(2*π)*(8+4*n)

theorem smooth (t : 2 ≤ d) (h : 3 ≤ L) {n : ℕ} (b : 2*(3*bulk q+4*2^n+1)+1 < L)
    (w : Closed q) (s : wraps z (2^n) q) (p : d = 2 → ∀ i j, net (q i j) = 0) :
    ∃ f, (∀ x, 3*bulk q+4*2^n+1 < sep x z → f x = 0) ∧
      ‖lift (piece z (2^n) q) - Glow.grad f‖ ≤ budget d (bulk q) n := by
  rcases t.eq_or_lt with e|e
  · subst d
    obtain ⟨f,g,r⟩ := Spread.smooth (by omega : 2*(4*2^n+1)+1<L) w s (p rfl _ _)
    exact ⟨f,fun x t => g x (by omega),r.trans (le_add_of_nonneg_left (by unfold fee;positivity))⟩
  obtain ⟨f,g,r⟩ := smooth_space e h (by omega) w s
  exact ⟨f,fun x t => g x (by omega),r.trans (le_add_of_nonneg_right (by positivity))⟩

end Loop
end HH
