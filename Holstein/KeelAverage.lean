module

public import Holstein.KeelDipole
public import Holstein.GroveThree

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {d N L b : ℕ} [NeZero L] [NeZero N]
    {j : d ≤ 3} {v p τ : ℝ} {S : Trial ρ₀}
    {a : Sites d L → Color} {D F : Glow.Field d L} {x y : Sites d L}
    {O : Glow.Field d L → ℝ≥0∞} {Q X : Finset (Sites d L)}
variable [NeZero S.m]
variable {P : Wall.Dist (Tri.Config d N L)}
open scoped Classical
variable (h : Rich j N L b τ p S v P)

include h in
theorem Rich.coherent (r : Grove.reads x y F) (l : ‖F‖ ≤ 30) :
    1/2 ≤ P.avg (align x y) := by
  have q := h.dipole r l
  have a := h.weight_eq
  unfold Marginal at a
  have z (t : Tri.Config d N L) : defect x y t * point S v 0 t =
      Period.Z S d L v * (P.w t - P.w t*align x y t) := by rw [a,defect];ring
  simp_rw [z,← mul_sum,sum_sub_distrib,P.total] at q
  have i : 0 < Period.Z S d L v := Macro.part_pos _ _
  have g : 1-P.avg (align x y) ≤ 1/2 :=
    le_of_mul_le_mul_left (q.trans_eq (mul_comm _ _)) i
  linarith only [g]

theorem three {j : 3 ≤ 3} {P : Wall.Dist (Tri.Config 3 N L)}
    (g : Rich j N L b τ p S v P) (x y : Sites 3 L) :
    1/2 ≤ P.avg (align x y) := by
  obtain ⟨F,w,t⟩ := Grove.read_three x y
  exact g.coherent w t

end Keel
end HH
