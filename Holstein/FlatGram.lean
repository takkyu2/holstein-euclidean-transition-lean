module

public import Holstein.Neutral

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Moment

open Matrix Heat Flow Word Macro Transport EndTrace

variable {X : Type} [Fintype X] [DecidableEq X]

variable {c h : ℝ} {A B M : Op (Spins X)}

def spot (b : Bool) (i : GroupState X) := (size X - sign b * totalZ i) / 2

theorem spot_diag (X : Type) [Fintype X] [DecidableEq X] (b : Bool) :
    liftSum X (unitM b b) = diagonal (spot b) := by
  let f (x : Bool) := if x=b then (1:ℝ) else 0
  have t : unitM b b = diagonal f := by
    ext i j; cases b <;> cases i <;> cases j <;> norm_num [f,unitM,diagonal_apply]
  have g (x : X) : Macro.piece x (diagonal f) = diagonal
      (fun i : GroupState X => f (i x)) := (place_law x).diag _
  simp only [t,liftSum,g]
  ext i j
  by_cases e : i=j
  · subst j; simp only [Matrix.sum_apply,diagonal_apply_eq]
    rw [z_formula i f]
    cases b <;> norm_num [f,sign,spot] <;> ring
  simp [e,Matrix.sum_apply]

theorem spot_rot (X : Type) [Fintype X] [DecidableEq X] (b : Bool) :
    rot (cartan X) (liftSum X (unitM b b)) = diagonal (spot b) := by
  rw [spot_diag,rot,commute_charge (cartan X) (z:=spot b)
    (fun i j t => by rw [spot,spot,(cas_frame X).choose_spec.2 i j t]),
    Matrix.mul_assoc,(frame_ortho X).right,Matrix.mul_one]

theorem see_flat (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (a b : Bool) :
    see (op X (a,b,b)) = diagonal (fun i => symbol (a,b,b) (point i)) := by
  rw [op,see_group,spot_rot,side_diag]
  ext i j
  by_cases g : i=j
  · subst j
    rw [Matrix.smul_apply,smul_eq_mul,diagonal_apply_eq,diagonal_apply_eq,spot]
    have n := size_pos X
    cases a <;> simp [pick,point,symbol,bloch] <;> field_simp
  simp [g]

theorem see_pair (X : Type) [Fintype X] [DecidableEq X] (b : Bool) :
    see (op X (false,!b,b) * op X (false,b,!b)) =
      diagonal (fun i => sqAmp b i.1) := by
  have g : op X (false,b,!b) = transverse X false b := by
    cases b; exact op_dn ..; exact op_up ..
  have k : op X (false,!b,b) = (transverse X false b)ᵀ := by
    rw [transverse_T];cases b; exact op_up ..; exact op_dn ..
  rw [k,g,see_sq];rfl

theorem pair_symbol (p : Point) (e : Bool) :
    symbol (false,!e,e) p * symbol (false,e,!e) p = (p.1.2 / 2)^2 := by
  cases e <;> simp [symbol,pick,sq]

end Moment
end HH
