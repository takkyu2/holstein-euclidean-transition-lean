module

public import Holstein.LocalWeight

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace EndTrace

open Matrix Heat Flow Word

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {x y : Site X} {s r u v : Bool} {σ τ : Spins X}

def parity (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) (b : Bool) : Op (Basis X K) :=
  diagonal fun z => if oddSector z = b then 1 else 0

def endpoint (K : ℕ) (x y : Site X) (s r u v : Bool) (t : ℝ) :=
  ((parity X K false * (enter K x s u)ᵀ) *
    (kernel (base X K) t * (parity X K true * enter K y r v))).submatrix
      (atomGround K) (atomGround K)

def spinUnit (x y : Site X) (s r u v : Bool) : Op (Spins X) :=
  if x = y ∧ v = u then loc x (unitM s r) else 0

theorem expand_end (x y : Site X) (s r u v : Bool) (t : ℝ) (K : ℕ) (σ τ : Spins X) :
    endpoint K x y s r u v t σ τ = if τ y = r then
      ∑ n : Ph K, (enter K x s u (defect τ y v n) (atomGround K σ) *
        exp (-t * (n.val+1/2))) * shift r 0 n else 0 := by
  let F (z : Basis X K) := enter K x s u z (atomGround K σ) *
    (exp (-t * energy z) * if oddSector z = true then 1 else 0)
  have e : endpoint K x y s r u v t σ τ = ∑ z, F z * enter K y r v z (atomGround K τ) := by
    rw [endpoint,submatrix_apply,Matrix.mul_apply]
    refine sum_congr rfl fun z _ => ?_
    rw [parity,diagonal_mul,transpose_apply,base,diagonal_kernel,diagonal_mul,parity,
      diagonal_mul,vacuum_even]
    simp only [ite_true,one_mul,F,mul_assoc]
  rw [e,sum_incoming]
  simp only [F,defect_energy,defect_odd,ite_true,mul_one]

theorem evaluate (x y : Site X) (s r u v : Bool) (t : ℝ) (K : ℕ) :
    endpoint K x y s r u v t = sumAmp K s r t • spinUnit x y s r u v := by
  ext σ τ
  rw [expand_end,Matrix.smul_apply,smul_eq_mul,spinUnit]
  by_cases e : x=y
  · subst y
    have u1 (n : Ph K) : shift s 0 n * exp (-t * (n.val+1/2)) * shift r 0 n =
        ampTerm s r t n := by unfold ampTerm; ring
    by_cases c : v = u
    · simp only [same_label,c,ite_true,true_and,loc,unitM,embed,of_apply,
        ite_mul,zero_mul,u1,sum_ite_irrel,sum_const_zero,sumAmp]
      split_ifs <;> simp_all
    · simp [same_label,c]
  · simp [other_label e,e]

theorem endpoint_limit (x y : Site X) (s r u v : Bool) (t : ℝ) (σ τ : Spins X) :
    Tendsto (fun K => endpoint K x y s r u v t σ τ) atTop
      (𝓝 (exactAmp s r t * spinUnit x y s r u v σ τ)) := by
  simp_rw [evaluate,Matrix.smul_apply,smul_eq_mul]
  exact (amp_limit _ _ _).mul_const _

end EndTrace
end HH
