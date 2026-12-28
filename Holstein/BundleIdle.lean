module

public import Holstein.BundleLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bundle

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] {m k : ℕ}
    (D : Book ρ₀) (a : V → Color) (u : V → ℂ) (θ : V → ℝ)
    (w : P → ℂ) (F : P → V → Letter)


def digit (z : Option Letter) (b : Bool) := z.getD (false,b,b)
def fee (z : Option Letter) (b : Bool) : ℂ := if z.isSome && b then 0 else 1

def event (z : Option Letter) (j : Fin m) : COp (Spins (Fin m)) :=
  z.elim 1 fun v => complexify (Port.unit v j)

def value (D : Book ρ₀) (a : Color) (θ : ℝ) (z : Option Letter) : ℂ :=
  z.elim 1 (signal D a θ)

theorem diag_pair : unitM false false + unitM true true = (1:Op Bool) := by
  ext i j
  cases i <;> cases j <;> norm_num [unitM,Matrix.one_apply]

theorem add_event (z : Option Letter) (j : Fin m) :
    event z j = ∑ b : Bool, fee z b • complexify (Port.unit (digit z b) j) := by
  cases z with
  | some v => simp [event,fee,digit]
  | none =>
    simp only [event,Option.elim_none,Fintype.sum_bool,fee,digit,Option.getD_none,
      Option.isSome_none,Bool.false_and,Bool.false_eq_true,↓reduceIte,one_smul,Port.unit]
    rw [add_comm]
    have h : loc (false,j) (unitM false false) + loc (false,j) (unitM true true) = 1 := by
      rw [← loc_add,diag_pair,loc_one]
    rw [← cIdentity,← h]
    ext i l
    simp only [complexify,Matrix.map_apply,Matrix.add_apply,Complex.ofReal_add]

theorem add_value (D : Book ρ₀) (a : Color) (θ : ℝ) (z : Option Letter) :
    value D a θ z = ∑ b : Bool, fee z b * signal D a θ (digit z b) := by
  cases z with
  | some v => simp [value,fee,digit]
  | none =>
    simp [value,fee,digit,signal,grade,wave,symbol,sign]
    ring

theorem pack_sum {V B I : Type} [Fintype V] [DecidableEq V] [Fintype B]
    (F : V → B → COp I) :
    pack (fun v => ∑ b, F v b) = ∑ x : V → B, pack (fun v => F v (x v)) := by
  ext i j
  simp only [pack_apply,Matrix.sum_apply,Fintype.prod_sum]

end Bundle
end HH
