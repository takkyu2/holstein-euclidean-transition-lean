module

public import Holstein.WaveOrder

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}

def base (k : ℝ) (x : E) := k/2 * ‖x‖^2

omit [FiniteDimensional ℝ E] in
theorem base_chord (k : ℝ) (x v : E) :
    chord (base k) x v = k * ‖v‖^2 := by
  simp only [base,chord,norm_add_sq_real,norm_sub_sq_real]
  ring

omit [FiniteDimensional ℝ E] in
theorem base_stiff (p : 0 < k) : Stiff (⊤ : Submodule ℝ E) k (base k) := by
  refine ⟨fun x v => by unfold line base;fun_prop,p,fun v _ x => (base_chord ..).ge,fun _ => ⟨0,?_⟩⟩
  intro t _ z _ x
  rw [base_chord,neg_zero];positivity

omit [FiniteDimensional ℝ E] in
theorem Elastic.cont (p : Elastic U k R) : Continuous U := by
  let f (x : E) := U x - base k x
  have j : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul (K:=⟨|R|,abs_nonneg _⟩) ?_).continuous
    intro x y
    rw [Real.dist_eq,dist_eq_norm]
    have t := p y (x-y) Submodule.mem_top
    rw [add_sub_cancel] at t
    exact t.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  convert j.add (show Continuous (base k : E → ℝ) by unfold base;fun_prop) using 1
  ext x;simp [f]

def restore (l : List E) (k : ℝ) (U : E → ℝ) (x : E) :=
  fill l k U x - reduce l (base k) 0

theorem restore_chord (l : List E) (k : ℝ) (U : E → ℝ) (x v : E) :
    chord (restore l k U) x v =
      chord (reduce l U) x v + k * ‖(space l).starProjection v‖^2 := by
  rw [← fill_chord]
  unfold chord restore;ring

end Wave
end HH
