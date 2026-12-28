module

public import Holstein.WaveRestore

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {j o : List E} {A B : E → ℝ≥0∞}

omit [FiniteDimensional ℝ E] in
theorem bound_edge (e : Lip I (base k) U R) (h : v ∈ I) (p : allowed l U)
    (t : v ∈ (space l)ᗮ) (x : E) :
    |reduce l U (x+v)-reduce l U x-(k/2 * ‖x+v‖^2 - k/2 * ‖x‖^2)| ≤ R * ‖v‖ := by
  apply oscillation p
  intro z g
  have j := e (x+z) v h
  have s : ‖x+z+v‖^2-‖x+z‖^2 = ‖x+v‖^2-‖x‖^2 := by
    simp only [norm_add_sq_real,inner_add_left,(Submodule.mem_orthogonal _ _).mp t z g]
    ring
  have u := congrArg (k/2 * ·) s
  rw [show U (x+z+v)-U (x+z)-(k/2*‖x+v‖^2-k/2*‖x‖^2) =
    U (x+z+v)-k/2*‖x+z+v‖^2-(U (x+z)-k/2*‖x+z‖^2) by linarith only [u]]
  exact j

theorem Lip.restore_of (e : Lip I (base k) U R) (y : 0 ≤ R)
    (p : allowed l U) (b : space l ≤ I) :
    Lip I (base k) (restore l k U) R := by
  intro x v h
  have a := bound_edge (v:=cut (space l) v) e (I.sub_mem h (b (inside _ v))) p (cut_orth (space l) v) (cut (space l) x)
  rw [restore,restore,base,base,sub_right_comm _ (reduce ..),sub_right_comm (fill l k U x) (reduce ..),
    sub_sub_sub_cancel_right,fill_rest,fill_rest,cut_add]
  exact le_trans (le_of_eq (congrArg abs (by ring)))
    (a.trans (mul_le_mul_of_nonneg_left (shrink_cut _ _) y))

omit [FiniteDimensional ℝ E] in
theorem Lip.grow (e : Lip I U V R) (p : R ≤ C) : Lip I U V C :=
  fun x v h => (e x v h).trans (mul_le_mul_of_nonneg_right p (norm_nonneg _))

theorem Lip.clean (e : Lip I (fill l k U) (fill l k V) R) :
    Lip I (restore l k U) (restore l k V) R := by
  intro x v h
  simpa only [restore,sub_sub_sub_cancel_right] using e x v h

end Wave
end HH
