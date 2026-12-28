module

public import Holstein.TransferColumn

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Transition

open Word Matrix Heat Flow EndTrace Bridge Schur

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] {K : ℕ}
    {g : E → Link W} {T : Op (State W K)}


theorem shift_cross (b r s : Bool) (k : ℕ) :
    shift (chip b r) 0 k * shift (chip b s) 0 k =
      shift (!r) 0 k * shift (!s) 0 k := by
  rw [shift_pair,shift_pair]
  cases b <;> simp [chip]

omit [Fintype W] [DecidableEq W] in
theorem rates_product (e : Link W) (s t : Low W) (p : Exc K) (a : active e s) (b : active e t) :
    amplitude e s p * amplitude e t p / (1+p.2.1.val+p.2.2.val) =
    e.scale^2 * prop (s e.x) (t e.x) (p.2.1.val,p.2.2.val) := by
  have u : signAt e p.1 ^ 2 = 1 := by unfold signAt;split <;> simp
  rw [amplitude,amplitude,ite_eq_left a,ite_eq_left b,prop,amp,amp]
  unfold active at a b
  rw [a,b,mul_mul_mul_comm (_ * _ * _) (shift _ _ _) (_ * _ * _) (shift _ _ _),shift_cross]
  rw [← mul_div_assoc]
  congr 1
  linear_combination e.scale^2 * shift (s e.x) 0 p.2.1 * shift (t e.x) 0 p.2.1 *
    shift (!s e.x) 0 p.2.2 * shift (!t e.x) 0 p.2.2 * u

def earned (K : ℕ) (e : Link W) (s t : Low W) :=
  if outside e s t ∧ active e s ∧ active e t then
    2 * e.scale^2 * virtual K (s e.x) (t e.x) else 0

theorem earn (e : Link W) (s t : Low W) (K : ℕ) :
    ∑ p : Exc K, amplitude e t p *
      ((if outside e s t then amplitude e s p else 0) / (1+p.2.1.val+p.2.2.val)) =
    earned K e s t := by
  by_cases h : outside e s t
  · by_cases a : active e s
    · by_cases b : active e t
      · simp only [earned,ite_eq_left (And.intro h (And.intro a b)),ite_eq_left h,
          ← mul_div_assoc,mul_comm (amplitude e t _) (amplitude e s _),rates_product e s t _ a b,Fintype.sum_prod_type,Fintype.sum_bool,
          ← Finset.mul_sum,virtual]
        ring
      simp [earned,amplitude,b]
    simp [earned,amplitude,a]
  simp [earned,h]

end Transition
end HH
