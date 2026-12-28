module

public import Holstein.SewLayout

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sew

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle Transition Relay

variable {W X V : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] {K m : ℕ}


def line (K : ℕ) (x : W) (A : Op (Ion K)) (f : W → Bool) :=
  Bundle.slot x A * diagonal (stringOf f)

def mode (K : ℕ) (o : Layout W) (x : W) (γ : Bool) :=
  line K x (electronOp K (annihilator γ)) (o.front x)

omit [DecidableEq W] in
theorem row_sign (o p : Layout W) (x : W) (s : State W K) :
    Twist.row (delta o p) (flags s) x =
      stringOf (o.front x) s * stringOf (p.front x) s := by
  rw [Twist.row,stringOf,stringOf,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold flags delta
  cases (o.front x i) <;> cases (p.front x i) <;> cases (s i).1.1 <;> simp [sign]

theorem flip_mode (o p : Layout W) (x : W) (γ : Bool) (K : ℕ) :
    twist (factor o p) (mode K o x γ) = mode K p x γ := by
  ext s t
  simp only [twist_at,mode,line,Matrix.mul_diagonal,slot_place]
  split
  · next h =>
    by_cases d : electronOp K (annihilator γ) (s x) (t x) = 0
    · simp [d]
    have a := annihilator_odd γ (a:=(s x).1) (b:=(t x).1) (left_ne_zero_of_mul d)
    have n : flags t x ≠ flags s x := (Twist.flipped (x:=s x) (y:=t x) a).symm
    have m (i : W) (e : i ≠ x) : flags t i = flags s i := by
      simp only [flags,(patch s t x).mp h i e]
    have b := Twist.gauge_flip (sym o p) (refl o p) (unit o p) _ _ _ n m
    rw [mul_comm (factor o p s),factor,factor,b,row_sign]
    calc
      _ = electronOp K (annihilator γ) (s x) (t x) * stringOf (p.front x) t *
          stringOf (o.front x) t ^ 2 := by ring
      _ = _ := by rw [string_sq,mul_one]
  simp

def hopMode (K : ℕ) (o : Layout W) (x y : W) :=
  ∑ γ, ((mode K o x γ)ᵀ * mode K o y γ + (mode K o y γ)ᵀ * mode K o x γ)

theorem flip_hop (o p : Layout W) (x y : W) (K : ℕ) :
    twist (factor o p) (hopMode K o x y) = hopMode K p x y := by
  simp only [hopMode,twist_sum,twist_add,twist_mul (fac_sq o p),twist_T,flip_mode]

end Sew
end HH
