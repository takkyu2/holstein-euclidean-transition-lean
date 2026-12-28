module

public import Holstein.WaveSpherical

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}

theorem transfer
    (p : Stiff (space l) k U) (q : Stiff (space l) k V)
    (b : basis l) (u : 0 ≤ s) (y : 0 < m)
    (g : space l ≤ I) (z : v ∈ (space l)ᗮ) (j : v ∈ I)
    (d : round I t m U) (f : round I t m V)
    (c : Lip (space l) U V s) (e : ∀ x, |U x + shift v V x - (V x + shift v U x)| ≤ a)
    (x : E) :
    |reduce l V (x+v) - reduce l U (x+v) - (reduce l V x - reduce l U x)| ≤
      a + 5*s*(3*m*‖v‖)/(4*k) := by
  have h : Quad (space l) k s (3*m*‖v‖) U V (shift v U) (shift v V) :=
    ⟨p,q,p.move v,q.move v,c,c.move v,horizontal d y j g z,horizontal f y j g z⟩
  have i := h.mixed le_rfl b u (by positivity) e x
  rw [shift_reduce,shift_reduce,shift,shift] at i
  exact le_trans (le_of_eq (congrArg abs (by ring))) i

theorem shrink
    (p : Stiff (space l) k U) (q : Stiff (space l) k V)
    (b : basis l) (u : 0 ≤ s) (y : 0 < m) (r : 15*m ≤ k)
    (g : space l ≤ I) (z : v ∈ (space l)ᗮ) (j : v ∈ I)
    (d : round I t m U) (f : round I t m V)
    (c : Lip (space l) U V s)
    (e : ∀ x, |U x + shift v V x - (V x + shift v U x)| ≤ s*‖v‖/4)
    (x : E) :
    |reduce l V (x+v) - reduce l U (x+v) - (reduce l V x - reduce l U x)| ≤
      (s/2)*‖v‖ := by
  refine (transfer p q b u y g z j d f c e x).trans ?_
  have i : 5*s*(3*m*‖v‖)/(4*k) ≤ s*‖v‖/4 := by
    rw [div_le_iff₀ (by linarith only [p.pos])]
    linarith only [mul_le_mul_of_nonneg_left r (show 0 ≤ s*‖v‖ by positivity)]
  linarith only [i]

end Wave
end HH
