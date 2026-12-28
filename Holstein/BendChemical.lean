module

public import Holstein.BendTime
public import Holstein.ResponseZ

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bend

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]


open Product

theorem separate (K : ℕ) (w : Edge X → ℝ) (t μ β δ : ℝ) (z : Hops X) :
    Product.generator K w t (μ+δ) β z =
      diagonal (fun i => (↑(β*δ*total i):ℂ)) + ((-β) • complexify (HH.ham K w t μ) +
        (β*t) • (kineticC K w z - kineticC K w (fun _ _ => 1))) := by
  rw [← no_phase]
  simp only [Product.generator,shiftC,smul_add,add_smul,smul_sub,← mul_smul]
  have a : (β*δ) • complexify (diagonal total : Op (Basis X K)) =
      diagonal (fun i => (↑(β*δ*total i):ℂ)) := by
    ext i j
    simp only [complexify,Matrix.smul_apply,Matrix.map_apply,Complex.real_smul,diagonal_apply]
    split <;> simp
  rw [a]
  abel

theorem weighted (M : COp X) (f : X → ℝ) (b : ∀ i j, f i ≠ f j → M i j = 0) :
    trace (NormedSpace.exp (diagonal (fun i => (f i:ℂ)) + M)) =
      ∑ i, (exp (f i) : ℂ) * NormedSpace.exp M i i := by
  rw [Matrix.exp_add_of_commute _ _ (commute_num f M b),Matrix.exp_diagonal]
  simp only [trace,diag_apply,diagonal_mul,Pi.coe_exp,Complex.ofReal_exp,
    Complex.exp_eq_exp_ℂ]

end Bend
end HH
