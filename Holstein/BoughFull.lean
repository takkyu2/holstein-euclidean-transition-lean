module

public import Holstein.BoughPatch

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

theorem total (v : ℝ) (h : ∀ i, (z i).tilt = (v:ℂ)) :
    (Net.partition (note g S z x) A:ℂ) = bare g A S z (fun i => (x i:ℂ)) := by
  simp only [Net.partition,Complex.ofReal_sum,upright g _ S z x v h,signal,recover]

theorem divide (v : ℝ) (h : ∀ i, (z i).tilt = (v:ℂ)) (a : Disjoint A B)
    (d : Disjoint (touch g A) (touch g B)) :
    note g S z x (A ∪ B) = note g S z x A * note g S z x B := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,upright g _ S z x v h,signal]
  exact mob_factor _ a fun C p D r => multiply g C S z _ (d.mono (touch_sub g p) (touch_sub g r))

end Bough
end HH
