module

public import Holstein.KeelHarmonic

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period
variable {ρ₀ : Option Bool} {N : ℕ} [NeZero N] {n : ℤ}
variable (S : Trial ρ₀) [NeZero S.m] (s : 2*(S.m+1) < N)
    {V : Type} [Fintype V] [DecidableEq V]

include s in
theorem full (u t : ℝ) (z : n ∈ modes 1) (a : Color) (i j : Basis (Fin S.m) S.K) :
    (∑ v : Tri.Dial N, character (t+Tri.arg v) n *
      Port.full S.m S.K S.D a u (t+Tri.arg v) i j) =
      ∑ v : Tri.Dial N, character (Tri.arg v) n * Port.full S.m S.K S.D a u (Tri.arg v) i j := by
  have m : n ∈ modes S.m := by
    have e := NeZero.pos S.m
    simp only [modes,mem_Icc] at *
    constructor <;> omega
  have g : 0 < unitW S N u a := by
    unfold unitW
    have p : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    exact div_pos (mul_pos (mul_pos (part_pos ..) (density_pos _ _)) (exp_pos _)) (by positivity)
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr g.ne')
  simp only [Finset.mul_sum,mul_left_comm (unitW S N u a : ℂ) (character ..),unweight,
    mul_left_comm (character ..) (↑(exp _)/(2*N))]
  simp only [← Finset.mul_sum,shifted S s t m z,harmonic S s m z]

end Keel
end HH
