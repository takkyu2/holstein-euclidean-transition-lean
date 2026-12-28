module

public import Holstein.MarksWave

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Marks

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period

variable {m K N : ℕ} {W V E : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype E]
variable (R : Trial ρ₀) (a : Color) (θ : ℝ) (i j : Basis (Fin R.m) R.K)


def constant (R : Trial ρ₀) (a : Color) (u : ℂ) :=
  (partAt R.D R.m:ℂ)⁻¹ * (Complex.exp (-u * (zsum (peak R.D a):ℂ)) / (massAtPeak R.D a:ℂ))

def character (u : ℂ) (x : ℝ) := Complex.exp (u*x)

theorem loc_formula (u : ℂ) :
    Port.full R.m R.K R.D a u θ i j =
      Marks.constant R a u * character (u/R.m) (total i) * mark R a θ i j := by
  rw [Port.full,filterOp,Matrix.smul_apply,smul_eq_mul,diagonal_mul]
  change (partAt R.D R.m : ℂ)⁻¹ *
    (Port.multiplier R.D a u (chargeZ R i) * mark R a θ i j) = _
  rw [Port.multiplier,charge_eq,constant,character,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_natCast]
  rw [show u * ((total i:ℂ) / R.m - (zsum (peak R.D a):ℂ)) =
    -u * (zsum (peak R.D a):ℂ) + u / R.m * (total i:ℂ) by ring,Complex.exp_add]
  ring

theorem local_star (u : ℝ) :
    conj (Port.full R.m R.K R.D a u θ i j) =
      character ((u:ℂ)/R.m) (total i - total j) * Port.full R.m R.K R.D a u θ j i := by
  rw [loc_formula,loc_formula,map_mul,map_mul,mark_star,constant,character,character,character]
  simp only [map_mul,map_div₀,map_inv₀,map_neg,Complex.conj_ofReal,← Complex.exp_conj,
    Complex.ofReal_sub,map_natCast]
  rw [mul_sub,Complex.exp_sub]
  field_simp

theorem local_angle (u : ℂ) (α : ℝ) :
    Port.full R.m R.K R.D a u (θ+α) i j =
      character ((α:ℂ)*Complex.I/2) (total i-total j) * Port.full R.m R.K R.D a u θ i j := by
  rw [loc_formula,loc_formula,turn_mark]
  unfold character phase
  ring

end Marks
end HH
