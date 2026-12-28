module

public import Holstein.PairDegree

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Phase

open Matrix Heat Flow Word Macro Transport EndTrace Moment

variable {X : Type} [Fintype X] [DecidableEq X]

variable {i j k : Infinity X} {D : Op (Infinity X)} {K : ℕ}

open Color

def zsite (s : Label) := if s.1 then 0 else -sign s.2
def readZ (i : Infinity X) :=
  ((∑ x, zsite (i (false,x)).1)/size X, (∑ x, zsite (i (true,x)).1)/size X)
def maskFull (X : Type) [Fintype X] (a : Color) :=
  diagonal (fun i : Infinity X => mask a (readZ i))
def bareTerm (X : Type) [Fintype X] [DecidableEq X] (R : ℝ) (a : Color) (k : ℤ) :=
  if k = 0 then maskFull X a else if a = sc then bareBand X R k else 0
def bareColor (X : Type) [Fintype X] [DecidableEq X] (R : ℝ) (a : Color) :=
  ∑ k ∈ modes (Fintype.card X), bareTerm X R a k

theorem mask_cut (X : Type) [Fintype X] [DecidableEq X] (a : Color) (K : ℕ) :
    sectionOp (maskFull X a) K = diagonal
      (fun i : Basis X K => mask a (readZ (number i))) := by
  ext i j
  simp only [sectionOp,submatrix_apply,maskFull,diagonal_apply,number_inj.eq_iff]

theorem mask_compress (X : Type) [Fintype X] [DecidableEq X] (a : Color) :
    source (maskFull X a) = readOp X (mask a) := by
  ext i j
  simp only [source,mask_cut,submatrix_apply,diagonal_apply,(atoms 0).eq_iff,readOp]
  rfl

theorem mask_contract (X : Type) [Fintype X] [DecidableEq X] (a : Color) (K : ℕ) :
    Bnd (sectionOp (maskFull X a) K) 1 := by
  rw [mask_cut]
  apply Bnd.diag zero_le_one
  intro i
  obtain ⟨e,b⟩ := mask_bounds a (readZ (number i))
  rwa [abs_of_nonneg e]

theorem source_term (X : Type) [Fintype X] [DecidableEq X] (R : ℝ) (a : Color) (k : ℤ) :
    source (bareTerm X R a k) = term X R a k := by
  rw [bareTerm,term]
  split
  · exact mask_compress X a
  split
  · exact source_band X R k
  rfl

theorem full_projection (X : Type) [Fintype X] [DecidableEq X] (R : ℝ) (a : Color) :
    source (bareColor X R a) = insertColor X R a := by
  ext i j
  simp only [insertColor,← source_term,bareColor,source,submatrix_apply,sectionOp,Matrix.sum_apply]

theorem zero_modes (X : Type) [Fintype X] [DecidableEq X] (R : ℝ) :
    bareTerm X R cp 0 + bareTerm X R cm 0 + bareTerm X R sc 0 = 1 := by
  ext i j
  simp only [bareTerm,↓reduceIte,maskFull,Matrix.add_apply,Matrix.diagonal_apply,
    Matrix.one_apply]
  split
  · exact mask_sum _
  simp

end Phase
end HH
