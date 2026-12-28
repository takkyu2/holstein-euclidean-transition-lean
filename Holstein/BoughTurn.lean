module

public import Holstein.BoughDraw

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

theorem blank (h : ∀ i ∈ Y, q i = 0) :
    draw g A Y S z q = Shard.raw g A Y S z := by
  have a : (fun i : ↥Y => q i) = 0 := funext fun i => h i i.2
  rw [draw,a,Bend.idle,Shard.raw]

theorem rotate (p : V → ℝ) (r : E → ℂ)
    (h : ∀ i ∈ Y, r i = q i + ↑(p (g i).1 - p (g i).2)) :
    draw g A Y S z r = draw g A Y S (Sprig.adjust p z) q := by
  let u := fun v : ↥(keys g A Y) => p (owner g v.val)
  exact Sprig.gauge S _ (fun i : ↥Y => q i) (tags g A Y z) u (fun i => r i)
    (by intro i; simpa [u,edge,pin,endAt] using h i i.2)

theorem wrap (p : V → ℝ) :
    draw g A Y S (Sprig.adjust p z) q = draw g A Y S (Sprig.adjust (Sprig.trim ∘ p) z) q :=
  Sprig.trimmed S (edge g A Y) (fun i => q i) (tags g A Y z) (fun v => p (owner g v.val))

theorem sheet (n : V → ℤ) (r : E → ℂ)
    (h : ∀ i ∈ Y, r i = q i + ↑(n (g i).1 • (2*π) - n (g i).2 • (2*π))) :
    draw g A Y S z r = draw g A Y S z q := by
  let u := fun v : ↥(keys g A Y) => n (owner g v.val)
  refine Eq.trans ?_ (Sprig.shift S (edge g A Y) (fun i : ↥Y => q i) (tags g A Y z) u)
  exact congrArg (fun r => Bend.entry S (edge g A Y) r (tags g A Y z)) (funext fun i =>
    by simpa [u,edge,pin,endAt] using h i i.2)

end Bough
end HH
