module

public import Holstein.AxialTerm

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Phase

open Word Matrix Heat Flow Macro Transport EndTrace Moment Color

def axialFull (X : Type) [Fintype X] (w : ℝ) (a : Color) :=
  diagonal (fun i : Infinity X => linearMask w a (readZ i))

def axialBare (X : Type) [Fintype X] [DecidableEq X] (w R : ℝ) (a : Color) (k : ℤ) :=
  if k = 0 then axialFull X w a else if a = sc then bareBand X R k else 0

theorem axial_cut (X : Type) [Fintype X] [DecidableEq X] (w : ℝ) (a : Color) (K : ℕ) :
    sectionOp (axialFull X w a) K = diagonal
      (fun i : Basis X K => linearMask w a (readZ (number i))) := by
  ext i j
  simp only [sectionOp,submatrix_apply,axialFull,diagonal_apply,number_inj.eq_iff]

theorem axial_source (X : Type) [Fintype X] [DecidableEq X] (w R : ℝ) (a : Color) (k : ℤ) :
    source (axialBare X w R a k) = axialTerm X w R a k := by
  rw [axialBare,axialTerm]
  split
  · ext i j
    simp only [source,axial_cut,submatrix_apply,diagonal_apply,(atoms 0).eq_iff,readOp]
    rfl
  split
  · exact source_band X R k
  rfl

theorem axial_cap (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (w R : ℝ) (a : Color)
    (k : ℤ) (K : ℕ) :
    Bnd (sectionOp (axialBare X w R a k) K) (|(quantum R)⁻¹| ^ k.natAbs) := by
  rw [axialBare]
  split
  · subst k
    rw [axial_cut,Int.natAbs_zero,pow_zero]
    exact Bnd.diag zero_le_one fun _ => linear_bound w a _
  split
  · exact band_cap X R k K
  exact (Bnd.zero (I:=Basis X K)).mono (by positivity)

theorem axial_modes (X : Type) [Fintype X] [DecidableEq X] (w R : ℝ) :
    axialBare X w R cp 0 + axialBare X w R cm 0 + axialBare X w R sc 0 = 1 := by
  ext i j
  simp only [axialBare,↓reduceIte,axialFull,Matrix.add_apply,Matrix.diagonal_apply,
    Matrix.one_apply]
  split
  · exact linear_sum w _
  simp

end Phase
end HH
