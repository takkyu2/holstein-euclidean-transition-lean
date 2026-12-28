module

public import Holstein.ZModel
public import Holstein.Marginal

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Word Matrix

variable {d m L K : ℕ} [NeZero m] [NeZero L]

def blockCell (x : Basis (Index d m L) K) (i : Box d L) : Basis (Fin m) K :=
  fun j => x (j.1,i,j.2)

def staggerCell (x : Basis (Index d m L) K) (i : Box d L) : ℝ :=
  stagger (blockCell x i)

def chargeProduct (m K : ℕ) (i j : Box d L) (x : Basis (Index d m L) K) :=
  staggerCell x i * staggerCell x j

def sampleAt (d m L : ℕ) [NeZero m] [NeZero L] (t β μ : ℝ)
    (K : ℕ) (f : Basis (Index d m L) K → ℝ) :=
  let A := HH.ham K (wire d m L) t μ
  (∑ x, f x * kernel A β x x) / Macro.part A β

def charged (m : ℕ) [NeZero m] (t β μ : ℝ) (i j : Box d L) (K : ℕ) :=
  sampleAt d m L t β μ K (chargeProduct m K i j)

def staggered (m : ℕ) [NeZero m] (t β μ : ℝ) (i j : Box d L) :=
  limUnder atTop (charged m t β μ i j)

end Z8
end HH
