module

public import Holstein.WaveIncrement

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}

omit [FiniteDimensional ℝ E] in
theorem free_edge (e : Elastic U k R) (p : allowed l U)
    (t : v ∈ (space l)ᗮ) (x : E) :
    |reduce l U (x+v)-reduce l U x-(k/2 * ‖x+v‖^2 - k/2 * ‖x‖^2)| ≤ R * ‖v‖ := by
  apply oscillation p
  intro z g
  have j := e (x+z) v Submodule.mem_top
  have s : ‖x+z+v‖^2-‖x+z‖^2 = ‖x+v‖^2-‖x‖^2 := by
    simp only [norm_add_sq_real,inner_add_left,(Submodule.mem_orthogonal _ _).mp t z g]
    ring
  have u := congrArg (k/2 * ·) s
  rw [show U (x+z+v)-U (x+z)-(k/2*‖x+v‖^2-k/2*‖x‖^2) =
    U (x+z+v)-k/2*‖x+z+v‖^2-(U (x+z)-k/2*‖x+z‖^2) by linarith only [u]]
  exact j

theorem fill_rest (l : List E) (U : E → ℝ) (k : ℝ) (x : E) :
    fill l k U x - k/2*‖x‖^2 =
      reduce l U (cut (space l) x) - k/2*‖cut (space l) x‖^2 := by
  rw [fill,recenter,pythagoras (space l) x];ring

theorem Elastic.fill_of (e : Elastic U k R) (y : 0 ≤ R) (p : allowed l U) :
    Elastic (fill l k U) k R := by
  intro x v _
  rw [fill_rest,fill_rest,cut_add]
  exact le_trans (le_of_eq (congrArg abs (by ring)))
    ((free_edge e p (cut_orth (space l) v) (cut (space l) x)).trans
      (mul_le_mul_of_nonneg_left (shrink_cut _ _) y))

end Wave
end HH
