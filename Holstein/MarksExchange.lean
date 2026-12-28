module

public import Holstein.MarksPair

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Marks

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period

variable {m K N : ℕ} {W V E : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype E]


variable {X : Type} [Fintype X] [DecidableEq X]

theorem swap_mask (w : ℝ) (a : Color) (x : Cell.Spin) :
    linearMask w (Tri.swap a) (x.2,x.1) = linearMask w a x := by
  have d : sectionZ w (x.2,x.1) = -sectionZ w x := by
    simp only [sectionZ,clipZ]
    rw [show (x.2-x.1)/2/w = -((x.1-x.2)/2/w) by ring]
    generalize (x.1-x.2)/2/w = r
    simp only [min_def,max_def]
    split_ifs <;> linarith
  cases a <;> simp [linearMask,selector,d,Tri.swap]
  ring

theorem swap_term (a : Color) (w r : ℝ) (n : ℤ) (u v : Infinity X) :
    axialBare X w r (Tri.swap a) n (change (swapGroups X) u) (change (swapGroups X) v) =
      axialBare X w r a n u v := by
  by_cases h : n=0
  · simp only [axialBare,h,↓reduceIte,axialFull,diagonal_apply,(change _).injective.eq_iff,
      swap_read,swap_mask]
  have f : Tri.swap a = .sc ↔ a = .sc := by cases a <;> simp [Tri.swap]
  simp only [axialBare,h,↓reduceIte,f]
  split
  · dsimp only [bareBand]
    split <;> exact power_name ..
  rfl

theorem swap_peak (D : Junction) (a : Color) :
    zsum (peak D (Tri.swap a)) = zsum (peak D a) := by
  cases a <;> simp [zsum,peak,Port.face,tip,Tri.swap,poleP,poleM,Cell.pole,add_comm]

theorem swap_mass (D : Junction) (a : Color) :
    massAtPeak D (Tri.swap a) = massAtPeak D a := by cases a <;> rfl

theorem swap_full (R : Run) (a : Color) (θ : ℝ) (u : ℂ) (i j : Basis (Fin R.m) R.K) :
    Port.full R.m R.K R.D (Tri.swap a) u θ (change (swapGroups _) i) (change (swapGroups _) j) =
      Port.full R.m R.K R.D a u θ i j := by
  simp only [Port.full,Port.uncut,filterOp,Matrix.smul_apply,diagonal_mul,Matrix.sum_apply,complexify,
    Matrix.map_apply,sectionOp,submatrix_apply,change_number,swap_term,
    Port.multiplier,swap_mass,swap_peak,swap_read,add_comm]

end Marks
end HH
