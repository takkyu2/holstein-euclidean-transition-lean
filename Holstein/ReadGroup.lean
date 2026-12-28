module

public import Holstein.ReadCS

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Moment

open Matrix Heat Flow Word Macro Transport EndTrace

variable {X : Type} [Fintype X] [DecidableEq X]

variable {c h : ℝ} {A B M : Op (Spins X)}

theorem loc_one (x : Site X) : loc x (1:Op Bool) = 1 := (place_law x).one

theorem pick_left (x : X) (A : Op Bool) :
    pull (join X) (loc (false,x) A) = tensor (Macro.piece x A) 1 := by
  have a := join_tensor (x,x) A (1:Op Bool)
  rw [tensor_on,loc_one,Matrix.mul_one,show Macro.piece x (1:Op Bool) = 1
    from (place_law x).one] at a
  exact a

theorem pick_right (x : X) (A : Op Bool) :
    pull (join X) (loc (true,x) A) = tensor 1 (Macro.piece x A) := by
  have a := join_tensor (x,x) (1:Op Bool) A
  rw [tensor_on,loc_one,Matrix.one_mul,show Macro.piece x (1:Op Bool) = 1
    from (place_law x).one] at a
  exact a

def side (b : Bool) (M : Op (GroupState X)) := if b then
  tensor (1 : Op (GroupState X)) M else tensor M (1 : Op (GroupState X))

theorem group_pull (X : Type) [Fintype X] [DecidableEq X] (b : Bool) (A : Op Bool) :
    pull (join X) (group X b A) = (size X)⁻¹ • side b (liftSum X A) := by
  ext i j
  rw [pull_app,group,Matrix.smul_apply,Matrix.smul_apply,Matrix.sum_apply]
  cases b
  · simp only [← pull_app (join X) (loc _ _),pick_left]
    simp [side,tensor,liftSum,Matrix.sum_apply,Finset.sum_mul]
  · simp only [← pull_app (join X) (loc _ _),pick_right]
    simp [side,tensor,liftSum,Matrix.sum_apply,Finset.mul_sum]

theorem see_group (X : Type) [Fintype X] [DecidableEq X] (b : Bool) (A : Op Bool) :
    see (group X b A) = (size X)⁻¹ • side b (rot (cartan X) (liftSum X A)) := by
  rw [see,group_pull,rot_scale,basis]
  cases b <;> simp only [side,Bool.false_eq_true,↓reduceIte,rot_ten,rot_one (frame_ortho X)]

def climb (X : Type) [Fintype X] [DecidableEq X] (b : Bool) :=
  group X b raising

theorem see_climb (X : Type) [Fintype X] [DecidableEq X] (b : Bool) :
    see (climb X b) = (size X)⁻¹ • side b (ladder X) := see_group ..

theorem climb_bnd (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (b : Bool) :
    Bnd (climb X b) 1 := group_bound X b u_bnd

def pick {Y : Type} (b : Bool) (p : Y × Y) := if b then p.2 else p.1

omit [DecidableEq X] in
theorem side_T (b : Bool) (L : Op (GroupState X)) :
    (side b L)ᵀ = side b Lᵀ := by
  cases b <;> simp [side,ten_T]

theorem side_mul (b : Bool) (L M : Op (GroupState X)) :
    side b L * side b M = side b (L*M) := by
  cases b <;> simp [side,ten_mul]

omit [DecidableEq X] in
theorem side_diag (b : Bool) (f : Vec (GroupState X)) :
    side b (diagonal f) = diagonal (fun i => f (pick b i)) := by
  have h : (1:Op (GroupState X)) = diagonal (fun _ => 1) := diagonal_one.symm
  cases b <;> simp only [side,Bool.false_eq_true,↓reduceIte,h,ten_diag,pick,one_mul,mul_one]

end Moment
end HH
