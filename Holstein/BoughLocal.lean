module

public import Holstein.BoughPrice
public import Holstein.BoughTurn

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Bough

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard
variable {ρ₀ : Option Bool}
variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)
variable (S : Trial ρ₀) (z : V → Sew.Tag) (q : E → ℂ) {U W : Finset E}
variable [Fintype E] {B : Finset V} (x : E → ℝ)

theorem localize (r : E → ℂ) (h : ∀ i ∈ touch g A, r i = q i) :
    bare g A S z r = bare g A S z q := by
  have t : (fun i : ↥(touch g A) => r i.1) = (fun i => q i.1) := funext fun i => h i i.2
  rw [bare,bare,due,due,draw,draw,t]
  exact congrArg (_ * ·) (prod_congr rfl fun i v => by rw [toll,toll,h i v])

theorem grad_add (n : V → ℤ) (y : E → ℝ)
    (h : ∀ i ∈ touch g A, y i = x i + (n (g i).1 • (2*π) - n (g i).2 • (2*π))) :
    bare g A S z (fun i => (y i:ℂ)) = bare g A S z (fun i => (x i:ℂ)) := by
  rw [bare,bare,due,due,sheet g A _ S z (fun i => (x i:ℂ)) n (fun i => (y i:ℂ))
    (by intro i a;rw [h i a,Complex.ofReal_add])]
  refine congrArg (_ * ·) (prod_congr rfl fun i a => ?_)
  rw [toll,toll,price_real,price_real,h i a,← sub_smul,periodic]

end Bough
end HH
