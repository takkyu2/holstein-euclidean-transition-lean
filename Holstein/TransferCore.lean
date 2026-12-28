module

public import Holstein.TransferLeg

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Transition

open Word Matrix Heat Flow EndTrace Bridge Schur

variable {W E : Type} [DecidableEq W] {K : ℕ}


def handX (n l : Bool) := n || l
def handY (n l : Bool) := (!n) && l

def connect (K : ℕ) (n l r γ : Bool) :=
  tensor (legAt K (handX n l) r γ) (legAt K (handY n l) r γ)

def core (K : ℕ) (n l : Bool) := ∑ r, ∑ γ, connect K n l r γ

theorem connect_T (K : ℕ) (n l r γ : Bool) :
    (connect K n l r γ)ᵀ = connect K n l (!r) γ := by
  cases r <;> rfl

theorem core_T (K : ℕ) (n l : Bool) : (core K n l)ᵀ = core K n l := by
  simp only [core,transpose_add,connect_T,Fintype.sum_bool,Bool.not_true,Bool.not_false]
  rw [add_comm (_+_)]

theorem core_hop (K : ℕ) (l : Bool) : core K true l = hop K := by
  rw [core,sum_comm,hopping]
  refine sum_congr rfl fun γ _ => ?_
  rw [Fintype.sum_bool,add_comm]
  rfl

theorem core_bound (K : ℕ) (n l : Bool) : Bnd (core K n l) 16 := by
  have h (r γ : Bool) : Bnd (connect K n l r γ) (2*2) :=
    (leg_bound ..).tensor' (leg_bound ..)
  exact (Bnd.sum (s:=univ) fun r _ => Bnd.sum (s:=univ) fun γ _ => h r γ).mono (by norm_num)

theorem core_split (K : ℕ) (n l : Bool) :
    core K n l = ∑ s : Bool, ∑ u : Bool,
      tensor (forwardLeg K (handX n l) s u)
        (forwardLeg K (handY n l) (chip n s) (chip n u)) := by
  cases n <;> cases l <;>
    simp only [core,connect,forwardLeg,handX,handY,chip,Fintype.sum_bool,
      Bool.true_or,Bool.false_or,Bool.not_true,Bool.not_false,Bool.false_and,
      Bool.true_and,Bool.false_eq_true,↓reduceIte] <;> abel

end Transition
end HH
