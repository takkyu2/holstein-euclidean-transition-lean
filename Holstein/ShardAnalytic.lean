module

public import Holstein.ShardFull
public import Holstein.FiniteField

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)
variable (S : Trial ρ₀) {N : ℕ} (x : V → Tri.Spin N)


def tone (u : ℂ) := Period.styleU S.D u ∘ x

theorem raw_mark (u : ℂ) :
    raw g A Y S (tone S x u) =
    Marks.graph S (edge g A Y) (fun v => x (owner g v.1)) u := rfl

omit [DecidableEq V] [DecidableEq E] in
theorem toll (u : ℂ) (i : E) : basic g S.D (tone S x u) i =
    Period.roadW S.D (x (g i).1) (x (g i).2) :=
  Replica.fee _ _ _

theorem raw_real (u : ℝ) :
    conj (raw g A Y S (tone S x u)) = raw g A Y S (tone S x u) :=
  Marks.graph_real S (edge g A Y) (fun v => x (owner g v.1)) u

theorem raw_entire :
    Differentiable ℂ (fun u => raw g A Y S (tone S x u)) :=
  Marks.entire S (edge g A Y) (fun v => x (owner g v.1))

variable [Fintype E]
def mark (u : ℂ) (B : Finset V) := weight g B S (tone S x u)
def real (u : ℝ) (B : Finset V) := (mark g S x u B).re

theorem real_eq (u : ℝ) : (real g S x u A : ℂ) = mark g S x u A := by
  apply Complex.conj_eq_iff_re.mp
  simp only [mark,weight,total,map_mul,raw_real,map_prod]
  refine congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
  unfold tax
  split
  · exact Complex.conj_ofReal _
  rw [map_inv₀,dyad,raw_real]

theorem analytic (d : ∀ u ∈ Fold.tube S.D.c, Valid g S (tone S x u)) :
    DifferentiableOn ℂ (fun u => mark g S x u A) (Fold.tube S.D.c) := by
  have f (i : E) :
      DifferentiableOn ℂ (fun u => tax g A S (tone S x u) i) (Fold.tube S.D.c) := by
    by_cases a : (g i).1 ∈ A
    · simp only [tax,a,↓reduceIte,toll]
      exact differentiableOn_const _
    simp only [tax,a,↓reduceIte,dyad]
    exact (raw_entire g ∅ {i} S x).differentiableOn.inv fun u h => d u h i
  have c (W : Finset E) :
      DifferentiableOn ℂ (fun u => ∏ i ∈ W, tax g A S (tone S x u) i) (Fold.tube S.D.c) := by
    induction W using Finset.induction_on with
    | empty => simp only [prod_empty];exact differentiableOn_const _
    | @insert i W hi ih => simp only [prod_insert hi];exact (f i).mul ih
  exact (raw_entire g A (touch g A) S x).differentiableOn.mul (c _)

end Shard
end HH
