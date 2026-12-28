module

public import Holstein.WaveGauge

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {j o : List E} {A B : E → ℝ≥0∞}

abbrev Duo (E : Type) := WithLp 2 (E × E)

def duo (v w : E) : Duo E := WithLp.toLp 2 (v,w)

def bothSpace (I : Submodule ℝ E) : Submodule ℝ (Duo E) where
  carrier := {z | z.fst ∈ I}
  zero_mem' := I.zero_mem
  add_mem' := fun x y => I.add_mem x y
  smul_mem' := fun r _ h => I.smul_mem r h

def firstCost (P : E → ℝ) (z : Duo E) := P z.fst

theorem Penalty.firstCost_of (q : Penalty I P) : Penalty (bothSpace I) (firstCost P) :=
  ⟨fun z => q.nn z.fst,fun s z => q.scales s z.fst,fun z v h => q.same z.fst v.fst h⟩

def stir (l : List E) (k : ℝ) (U : E → ℝ) (z : Duo E) :=
  reduce l (drift k 0 z.snd U) z.fst

theorem stir_duo (l : List E) (k : ℝ) (U : E → ℝ) (v w : E) :
    stir l k U (duo v w) = reduce l (drift k 0 w U) v := rfl

theorem stir_zero (l : List E) (k : ℝ) (U : E → ℝ) (v : E) :
    stir l k U (duo v 0) = reduce l U v := by rw [stir_duo,drift_zero]

theorem Twin.stir_of (p : Twin U U) (l : List E) (k : ℝ) :
    Twin (stir l k U) (stir l k U) := by
  intro z
  have t := (p.drift_of k 0 z.snd).reduce_of l z.fst
  rw [neg_zero] at t
  exact t

end Wave
end HH
