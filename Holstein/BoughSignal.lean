module

public import Holstein.BoughEntire
public import Holstein.PrismRaise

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

def signal (A : Finset V) (q : E → ℂ) := mob (fun B => bare g B S z q) A

def note (x : E → ℝ) (A : Finset V) := Prism.plug (signal g S z A) x

theorem clear : note g S z x ∅ = 1 := by
  simp only [note,Prism.plug,signal,mob_empty,unity,Complex.one_re]

theorem upright (v : ℝ) (h : ∀ i, (z i).tilt = (v:ℂ)) :
    (note g S z x A:ℂ) = signal g S z A (fun i => (x i:ℂ)) := by
  unfold note Prism.plug signal mob
  apply Complex.conj_eq_iff_re.mp
  simp only [map_sum,map_mul,map_pow,map_neg,map_one]
  exact sum_congr rfl fun B _ => congrArg (_ * ·)
    (Complex.conj_eq_iff_re.mpr (value g B S z x v h))

theorem sound (v : ℝ) (h : ∀ i, (z i).tilt = (v:ℂ)) (a : ∀ i, (z i).angle = 0) :
    note g S z (-x) A = note g S z x A :=
  congrArg Complex.re (mob_eq (fun B _ => symmetry g B S z x v h a))

theorem shift (n : V → ℤ) (y : E → ℝ)
    (h : ∀ i ∈ touch g A, y i = x i + (n (g i).1 • (2*π) - n (g i).2 • (2*π))) :
    note g S z y A = note g S z x A :=
  congrArg Complex.re (mob_eq (fun B e => grad_add g B S z x n y fun i t => h i (touch_sub g e t)))

theorem nearby (y : E → ℝ) (h : ∀ i ∈ touch g A, y i = x i) :
    note g S z y A = note g S z x A := by
  apply shift g A S z x (fun _ => 0)
  simpa using h

end Bough
end HH
