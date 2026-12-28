module

public import Holstein.SheetSolid

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Marks

variable {X : Type} [Fintype X] [DecidableEq X]

theorem swap_part (w : ℝ) (a : Color) (q : a ≠ .sc) (x : Cell.Spin) :
    partMask w (Tri.swap a) (x.2,x.1) = partMask w a x := by
  have d : sectionZ w (x.2,x.1) = -sectionZ w x := by
    simp only [sectionZ,clipZ]
    rw [show (x.2-x.1)/2/w = -((x.1-x.2)/2/w) by ring]
    generalize (x.1-x.2)/2/w = r
    simp only [min_def,max_def]
    split_ifs <;> linarith
  cases a <;> simp [partMask,d,Tri.swap] at q ⊢

theorem swap_B (a : Color) (q : a ≠ .sc) (w r : ℝ) (n : ℤ) (u v : Infinity X) :
    singleBare X w r (Tri.swap a) n (change (swapGroups X) u) (change (swapGroups X) v) =
      singleBare X w r a n u v := by
  by_cases h : n=0
  · simp only [singleBare,h,↓reduceIte,diagonal_apply,(change _).injective.eq_iff,
      swap_read,swap_part w a q]
  have j := Marks.swap_term .sc w r n u v
  simp only [axialBare,h,Tri.swap,↓reduceIte] at j
  simp only [singleBare,h,↓reduceIte,Matrix.smul_apply,j]

theorem flip_full (R : Trial (some true)) (a : Color) (q : a ≠ .sc) (θ : ℝ)
    (u : ℂ) (i j : Basis (Fin R.m) R.K) :
    Port.full R.m R.K R.D (Tri.swap a) u θ (change (swapGroups _) i) (change (swapGroups _) j) =
      Port.full R.m R.K R.D a u θ i j := by
  simp only [Port.full,Port.uncut,filterOp,Matrix.smul_apply,diagonal_mul,Matrix.sum_apply,complexify,
    Matrix.map_apply,sectionOp,submatrix_apply,change_number,swap_B a q,
    Port.multiplier,massAtPeak,Port.portion,peak,Port.face,swap_read,add_comm]

end Sheet
end HH
