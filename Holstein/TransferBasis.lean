module

public import Holstein.BundleFlat

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Transition

open Word Matrix Heat Flow EndTrace Bridge Schur

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] {K : ℕ}
    {g : E → Link W} {T : Op (State W K)}


def coeff (e : Link W) (p q : Bool) :=
  2 * e.scale^2 * (if p = q then Δ*J else J)

def pairUnit (e : Link W) (p q : Bool) :=
  tensor (unitM p q) (unitM (chip e.normal p) (chip e.normal q))

theorem unit_entry (e : Link W) (s t : Low W) (p q : Bool) :
    place e (pairUnit e p q) s t =
      if s e.x = p ∧ t e.x = q then
        (if outside e s t ∧ active e s ∧ active e t then (1:ℝ) else 0) else 0 := by
  simp only [place,embed,of_apply,pairUnit,pair,tensor,unitM,changePair]
  by_cases j : s e.x = p ∧ t e.x = q
  · obtain ⟨rfl,rfl⟩ := j
    simp only [outside,active,↓reduceIte,one_mul,ite_and]
    split_ifs <;> simp_all
  simp [j]

theorem basis (e : Link W) :
    benefit e = ∑ p : Bool, ∑ q : Bool, coeff e p q •
      (Bundle.slot e.x (unitM p q) * Bundle.slot e.y (unitM (chip e.normal p) (chip e.normal q))) := by
  simp_rw [← Bundle.tensor_link e]
  ext s t
  have r (p q : Bool) := unit_entry e s t p q
  unfold pairUnit at r
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,r,
    ite_and,mul_ite,mul_zero]
  simp [coeff,benefit,ite_and]

theorem recover (e : Link W) (b : e.normal = true) (d : e.scale = 1) :
    benefit e = place e recovery := by
  ext s t
  simp only [benefit,place,embed,of_apply,recovery,changePair,pair,active,outside,
    b,d,chip,↓reduceIte,one_pow,mul_one,ite_and]

end Transition
end HH
