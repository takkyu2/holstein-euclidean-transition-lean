module

public import Holstein.JoinArm

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Join

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (a : Layout (Atom V S.m)) (b : Layout (Atom W S.m))


def stack (S : Trial ρ₀) (V W : Type) : Space S V × Space S W ≃ Space S (V ⊕ W) :=
  cut V W _ _

def joint (K : ℕ) (l h : Bool) (a : Layout V) (b : Layout W) (x : V) (y : W) :=
  ∑ r, ∑ γ, tensor (arm K a l x r γ) (arm K b h y r γ)

theorem across (a : Layout (V × X)) (b : Layout (W × X)) (x : V × X) (y : W × X) :
    rel (cut V W X (Ion K)) (hopMode K (both a b) (L W x) (R V y)) =
      joint K true false a b x y := by
  have p : (P (V × X) K)ᵀ = P (V × X) K := diagonal_transpose _
  rw [joint,sum_comm]
  simp only [hopMode,rel_plus,rel_T,rel_mul,mode_L,mode_R,ten_T,transpose_one,ten_mul,
    p,Matrix.one_mul,Matrix.mul_one,Fintype.sum_bool,arm_in,arm_out,base_arm,adj_arm]
  abel

def acrossCells (S : Trial ρ₀) (l h : Bool) (a : Layout (Atom V S.m)) (b : Layout (Atom W S.m))
    (x : V) (y : W) :=
  ∑ r : Bool, ∑ j : Fin S.m, joint S.K l h a b (x,r,j) (y,Bridge.chip (xor l h) r,j)

theorem between (x : V) (y : W) :
    rel (stack S V W) (Sew.bridge S (both a b) (.inl x) (.inr y)) =
      acrossCells S true false a b x y := by
  simp only [Sew.bridge,rel_sum,acrossCells]
  exact sum_congr rfl fun r _ => sum_congr rfl fun j _ => across a b (x,r,j) (y,!r,j)

end Join
end HH
