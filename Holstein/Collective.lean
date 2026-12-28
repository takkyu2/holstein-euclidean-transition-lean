module

public import Holstein.LabelResult
public import Holstein.UnitZ

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow

abbrev GroupState (X : Type) := X → Bool

def zOp := diagonal (fun i => -sign i)
def raising := unitM true false

variable {X : Type} [Fintype X] [DecidableEq X]

def totalZ (i : GroupState X) := ∑ x, -sign (i x)
def piece (x : X) (A : Op Bool) : Op (GroupState X) :=
  embed (fun i => i x) (fun i a => Function.update i x a) A

def liftSum (X : Type) [Fintype X] [DecidableEq X] (A : Op Bool) : Op (GroupState X) :=
  ∑ x, piece x A

def up (X : Type) [Fintype X] [DecidableEq X] := liftSum X raising
def az (X : Type) [Fintype X] [DecidableEq X] := diagonal (totalZ (X:=X))

theorem disjoint_sites {x y : X} (h : x ≠ y) (A B : Op Bool) :
    piece x A * piece y B = piece y B * piece x A :=
  (place_law (U:=Bool) x).prod_app (place_law y)
    (fun _ _ => Function.update_of_ne h ..) (fun _ _ => Function.update_of_ne h.symm ..)
    (fun s a b => by rw [Function.update_comm h]) A B

theorem same_site (x : X) (A B : Op Bool) :
    br (piece x A) (piece x B) = piece x (br A B) := by
  rw [br,piece,piece,← (place_law x).mul,← (place_law x).mul]
  ext i j
  simp only [piece,br,embed,of_apply,Matrix.sub_apply]
  split <;> simp

theorem bracket (X : Type) [Fintype X] [DecidableEq X] (A B : Op Bool) :
    br (liftSum X A) (liftSum X B) = liftSum X (br A B) := by
  rw [liftSum,liftSum,br_sumL,liftSum]
  refine sum_congr rfl fun x _ => ?_
  rw [br_sumR,sum_eq_single x]
  · exact same_site x A B
  · exact fun y _ h => sub_eq_zero.mpr (disjoint_sites h.symm A B)
  · simp

theorem lift_T (X : Type) [Fintype X] [DecidableEq X] (A : Op Bool) :
    (liftSum X A)ᵀ = liftSum X Aᵀ := by
  rw [liftSum,transpose_sum,liftSum]
  exact sum_congr rfl fun x _ => (place_law x).trans A

theorem lift_scale (X : Type) [Fintype X] [DecidableEq X] (c : ℝ) (A : Op Bool) :
    liftSum X (c • A) = c • liftSum X A := by
  rw [liftSum,liftSum,Finset.smul_sum]
  refine sum_congr rfl fun x _ => ?_
  ext i j
  simp only [piece,embed,of_apply,Matrix.smul_apply]
  split <;> simp

theorem z_sum (X : Type) [Fintype X] [DecidableEq X] :
    liftSum X zOp = az X := by
  have p (x : X) : piece x zOp = diagonal (fun i : GroupState X => -sign (i x)) :=
    (place_law x).diag _
  simp only [liftSum,p]
  ext i j
  by_cases h : i=j <;> simp [az,Matrix.sum_apply,h,totalZ]

theorem plus_minus (X : Type) [Fintype X] [DecidableEq X] :
    br (up X) (up X)ᵀ = az X := by
  have l : br raising raisingᵀ = zOp := by
    rw [br,raising,unitM_T,unitM_mul,unitM_mul]
    ext i j; cases i <;> cases j <;> norm_num [unitM,zOp,diagonal_apply,sign]
  rw [up,lift_T,bracket,l,z_sum]

theorem z_plus (X : Type) [Fintype X] [DecidableEq X] :
    br (az X) (up X) = (2:ℝ) • up X := by
  have l : br zOp raising = (2:ℝ) • raising := by
    ext i j; rw [zOp,br_diag]
    cases i <;> cases j <;> norm_num [raising,unitM,sign]
  rw [← z_sum,up,bracket,l,lift_scale]

end Macro
end HH
