module

public import Holstein.PortSingle

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Port

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Phase.Color

variable {ρ₀ : Option Bool} {c H x y r U k : ℝ} {s : Cell.Spin} {h : ℕ → ℝ}


def singleTerm (X : Type) [Fintype X] [DecidableEq X] (w R : ℝ) (a : Color) (n : ℤ) :=
  if n = 0 then readOp X (partMask w a) else (1/4:ℝ) • band X R n

def singleBare (X : Type) [Fintype X] [DecidableEq X] (w R : ℝ) (a : Color) (n : ℤ) :=
  if n = 0 then diagonal (fun i : Infinity X => partMask w a (readZ i)) else (1/4:ℝ) • bareBand X R n

def act (o : Option Bool) (X : Type) [Fintype X] [DecidableEq X] :
    ℝ → ℝ → Color → ℤ → Op (Spins X) :=
  match o with
  | none => axialTerm X
  | some _ => singleTerm X

def uncut (o : Option Bool) (X : Type) [Fintype X] [DecidableEq X] :
    ℝ → ℝ → Color → ℤ → Op (Infinity X) :=
  match o with
  | none => axialBare X
  | some _ => singleBare X

theorem single_cut (X : Type) [Fintype X] [DecidableEq X] (w : ℝ) (a : Color) (K : ℕ) :
    sectionOp (diagonal (fun i : Infinity X => partMask w a (readZ i))) K =
      diagonal (fun i : Basis X K => partMask w a (readZ (number i))) := by
  ext i j
  simp only [sectionOp,submatrix_apply,diagonal_apply,number_inj.eq_iff]

theorem act_source (o : Option Bool) (X : Type) [Fintype X] [DecidableEq X]
    (w R : ℝ) (a : Color) (n : ℤ) : source (uncut o X w R a n) = act o X w R a n := by
  cases o
  · exact axial_source ..
  change source (singleBare X w R a n) = singleTerm X w R a n
  rw [singleBare,singleTerm]
  split
  · ext i j
    simp only [source,single_cut,submatrix_apply,diagonal_apply,(atoms 0).eq_iff,readOp]
    rfl
  exact congrArg ((1/4:ℝ) • ·) (source_band X R n)

end Port
end HH
