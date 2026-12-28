module

public import Holstein.WaveAdvance

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {j : List E}

theorem halve
    (p : Profile I k m P U) (q : Profile I k m P V)
    (f : J ≤ I) (g : space (l++j) ≤ J) (b : basis (l++j))
    (u : 0 ≤ s) (y : 0 < m) (r : 16*m ≤ k)
    (c : Lip I (fill j k U) (fill j k V) s)
    (z : Screen I J l j U V) :
    Lip J (fill (l++j) k U) (fill (l++j) k V) (s/2) := by
  have a := (other_end l j).trans (g.trans f)
  have t := extend_basis b
  have n := (project_le l j).trans g
  have P₁ := (p.fill_close a t).restrict f
  have Q₁ := (q.fill_close a t).restrict f
  have m₀ {v : E} := visible (v:=v) ((p.rigid a).law le_rfl t).1 ((q.rigid a).law le_rfl t).1 c u z
  have w (v : E) (h : v ∈ J) (e : v ∈ (space (l++j))ᗮ) (x : E) :
      |reduce (l++j) V (x+v)-reduce (l++j) U (x+v) -
        (reduce (l++j) V x-reduce (l++j) U x)| ≤ s/2*‖v‖ := by
    have i := shrink (P₁.rigid n) (Q₁.rigid n) (cut_basis b) u y (by linarith only [r]) n
      (orthogonal e) h P₁.round_of Q₁.round_of (c.restrict (n.trans f)) (m₀ h e) x
    simp only [more (profile_fill (g.trans f) b p),more (profile_fill (g.trans f) b q),
      add_sub_add_right_eq_sub] at i
    exact i
  intro x v e
  rw [fill_change]
  exact (w _ (cut_mem g e) (cut_orth _ _) x).trans
    (mul_le_mul_of_nonneg_left (shrink_cut _ _) (by positivity))

end Wave
end HH
