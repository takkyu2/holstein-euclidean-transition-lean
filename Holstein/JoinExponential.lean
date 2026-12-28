module

public import Holstein.JoinBox
public import Holstein.JoinTensor

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Join

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]


def leftAlg (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :
    COp I →+* COp (I × J) where
  toFun a := box a 1
  map_one' := box_id
  map_zero' := by ext;simp [box_at]
  map_mul' := fun x y => by rw [box_mul,Matrix.one_mul]
  map_add' := fun x y => by ext;simp [box_at,add_mul]

def rightAlg (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :
    COp J →+* COp (I × J) where
  toFun a := box 1 a
  map_one' := box_id
  map_zero' := by ext;simp [box_at]
  map_mul' := fun x y => by rw [box_mul,Matrix.one_mul]
  map_add' := fun x y => by ext;simp [box_at,mul_add]

theorem exp_left (A : COp I) :
    NormedSpace.exp (box A (1:COp J)) = box (NormedSpace.exp A) 1 := by
  refine (NormedSpace.map_exp (leftAlg I J) ?_ A).symm
  show Continuous (fun a : COp I => box a (1:COp J))
  unfold box;fun_prop

theorem exp_right (B : COp J) :
    NormedSpace.exp (box (1:COp I) B) = box 1 (NormedSpace.exp B) := by
  refine (NormedSpace.map_exp (rightAlg I J) ?_ B).symm
  show Continuous (fun b : COp J => box (1:COp I) b)
  unfold box;fun_prop

theorem box_exp (A : COp I) (B : COp J) :
    NormedSpace.exp (box A (1:COp J)+box (1:COp I) B) =
      box (NormedSpace.exp A) (NormedSpace.exp B) := by
  have h : Commute (box A (1:COp J)) (box (1:COp I) B) := by
    simp [Commute,SemiconjBy,box_mul]
  rw [Matrix.exp_add_of_commute _ _ h,exp_left,exp_right,box_mul,Matrix.mul_one,Matrix.one_mul]

omit [Fintype I] [DecidableEq I] in
theorem cplus (A B : Op I) : complexify (A+B) = complexify A + complexify B := by
  ext i j;simp [complexify]

theorem apart_exp (A : Op I) (B : Op J) (c : ℝ) :
    NormedSpace.exp (c • complexify (apart A B)) =
      box (NormedSpace.exp (c • complexify A)) (NormedSpace.exp (c • complexify B)) := by
  rw [apart,cplus,box_embed,box_embed,cIdentity,cIdentity,smul_add,← box_left,
    ← box_right _ (complexify B),box_exp]

end Join
end HH
