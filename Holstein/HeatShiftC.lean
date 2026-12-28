module

public import Holstein.ComplexHeat

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {I : Type} [Fintype I] {A B : COp I} {a b : ℝ}

theorem Control.real (h : Control A a) (s : ℝ) : Control (s • A) (|s| * a) := by
  have i : s • A = (s:ℂ) • A := by ext; simp [Complex.real_smul]
  rw [i]
  simpa only [Complex.norm_real,Real.norm_eq_abs] using h.scale (s:ℂ)

theorem Control.add (x : Control A a) (y : Control B b) : Control (A+B) (a+b) := by
  refine ⟨add_nonneg x.1 y.1,fun u v => ?_⟩
  rw [ses_add,add_mul,add_mul]
  exact (norm_add_le ..).trans (add_le_add (x.2 _ _) (y.2 _ _))

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D R t μ β : ℝ} {z : Hops X}

def perturbation (X : Type) [Fintype X] (D R t μ β : ℝ) :=
  |β| * (|t| * (16*R*(D*size X)) + |μ| * vol X)

theorem control_shift (hw : Budget w D) (a : Allowed z R) (K : ℕ) (t μ β : ℝ) :
    Control (β • shiftC K w t μ z) (perturbation X D R t μ β) :=
  (((kinetic_control hw a K).real t).add ((charge_estimate X K).real μ)).real β

theorem shifted_restrict (w : Edge X → ℝ) (z : Hops X) (t μ β : ℝ) (h : K ≤ L) :
    (β • shiftC L w t μ z).submatrix (grow h) (grow h) = β • shiftC K w t μ z := by
  ext i j
  rw [submatrix_apply,Matrix.smul_apply,same_shift,Matrix.smul_apply]

end Product
end HH
