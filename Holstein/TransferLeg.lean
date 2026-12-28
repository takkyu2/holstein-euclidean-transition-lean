module

public import Holstein.TransferThermal

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Transition

open Word Matrix Heat Flow EndTrace Bridge Schur

variable {K : ℕ}


def parity (K : ℕ) := diagonal (fun x : Ion K => sign x.1.1)
def leg (K : ℕ) (b γ : Bool) :=
  let A := electronOp K (annihilator γ)
  if b then Aᵀ * parity K else A
def legAt (K : ℕ) (b r γ : Bool) := if r then (leg K b γ)ᵀ else leg K b γ

def forwardLeg (K : ℕ) (b s u : Bool) :=
  legAt K b (if b then s else !s) (chip s u)
def multiplier (b s u : Bool) := if s then (if b then sign u else sign (!u)) else 1

theorem leg_bound (K : ℕ) (b r γ : Bool) : Bnd (legAt K b r γ) 2 := by
  have h : Bnd (electronOp K (annihilator γ)) 2 := by
    rw [electron_single]
    simpa [one_add_one_eq_two] using ((ionize_bound K false γ).T.add
      ((ionize_bound K true (!γ)).smul (sign γ)))
  have p : Bnd (parity K) 1 := Bnd.diag zero_le_one fun x => (sign_abs _).le
  have j : Bnd (leg K b γ) 2 := by
    cases b
    · exact h
    exact (h.T.mul p).mono (by norm_num)
  cases r
  · exact j
  exact j.T

theorem forward_entry (b s u t : Bool) (z : Ion K) :
    forwardLeg K b s u z (vac t) =
      if t=s ∧ z.1=(true,u) then multiplier b s u * shift s 0 z.2 else 0 := by
  cases b <;> cases s <;>
    simp only [forwardLeg,legAt,leg,parity,multiplier,chip,Bool.false_eq_true,↓reduceIte,
      electron_single,Matrix.transpose_apply,Matrix.mul_diagonal,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul] <;>
    simp [ionize,tensor,unitM,disp,vac,and_comm]
  all_goals by_cases q : z.1 = (true,u)
  all_goals cases t <;> cases u <;> simp_all [sign,Function.swap]

end Transition
end HH
