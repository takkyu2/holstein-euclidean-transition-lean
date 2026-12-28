module

public import Holstein.PeriodGas

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {ρ₀ : Option Bool} {N : ℕ} {V : Type} [Fintype V]

/-- The pure expansions retain the same ambient alphabet. Only the two
signs enter the physical sum, each with twice its reference weight. -/
def bill (o : Option Bool) (a : Color) : ℝ :=
  match o with
  | none => 1
  | some _ => if a = .sc then 0 else 2

def chip (R : Trial ρ₀) (N : ℕ) (u : ℝ) (a : Color) :=
  match ρ₀ with
  | none => unitW R N u a
  | some _ => bill ρ₀ a * unitW R N u a

def tray (R : Trial ρ₀) (u : ℝ) (x : V → Tri.Spin N) :=
  ∏ i, chip R N u (x i).1

def ticket (R : Trial ρ₀) (a : Color) (n : ℤ) := bill ρ₀ a • slice R a n

def portionZ (o : Option Bool) (w : ℝ) : Color → Cell.Spin → ℝ :=
  match o with
  | none => linearMask w
  | some _ => fun a x => bill o a * partMask w a x

theorem peel_chip (R : Trial ρ₀) (N : ℕ) (u : ℝ) (a : Color) :
    chip R N u a = bill ρ₀ a * unitW R N u a := by
  cases ρ₀
  · simp [chip,bill]
  rfl

theorem ticket_zero (R : Trial ρ₀) (a : Color) : ticket R a 0 =
    diagonal (fun i => portionZ ρ₀ (wc R.D.x R.D.y) a (chargeZ R i)) := by
  cases ρ₀
  · simp only [ticket,bill,one_smul,slice,Port.uncut,axialBare,↓reduceIte,axial_cut]
    rfl
  simp only [ticket,slice,Port.uncut,singleBare,↓reduceIte,single_cut]
  ext i j
  simp only [Matrix.smul_apply,diagonal_apply,portionZ,chargeZ,smul_eq_mul,mul_ite,mul_zero]

theorem credit (R : Trial ρ₀) (a : Color) (i j : Basis (Fin R.m) R.K) [NeZero N]
    (s : 2*R.m < N) (u : ℝ) :
    (∑ y : Tri.Dial N, (chip R N u a:ℂ) * entry R u (a,y) i j) =
      (exp (u * (total i / R.m)) : ℂ) * complexify (ticket R a 0) i j := by
  have n : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [peel_chip,Complex.ofReal_mul,entry,mul_assoc,unweight,
    ← Finset.mul_sum,mark_sum R s,ticket,complexify,map_apply,
    Matrix.smul_apply,smul_eq_mul]
  field_simp

end Period
end HH
