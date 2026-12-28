module

public import Holstein.KeelNear
public import Holstein.PulseModes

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

theorem flat_field {A : Roads d L → ℝ} (q : Z8.transverse A) :
    Glow.vec A ∈ (Glow.flat univ)ᗮ := by
  refine ((Glow.flat univ).mem_orthogonal _).mpr ?_
  rintro F ⟨u,t⟩
  have a := q u
  rw [Fintype.sum_prod_type] at a
  rw [field_inner,sum_comm]
  simp_rw [fun e => t e (mem_univ e),vec_eval]
  exact a

omit [NeZero L] in
theorem field_intensity (A : Roads d L → ℝ) :
    ‖Glow.vec A‖^2 = Z8.intensity A := by
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,vec_eval,Z8.intensity]

theorem lower (D : Book ρ₀) : 2*D.c/9 ≤ stiffness D.c D.s := by
  unfold stiffness
  have t : (1/3:ℝ)^2 ≤ D.s.2^2 := pow_le_pow_left₀ (by norm_num) D.latitude.le 2
  linarith only [mul_le_mul_of_nonneg_left t D.positive.le]

include h in
theorem Rich.axial (i : 0 < S.t) {A : Roads d L → ℝ} (q : Z8.transverse A) :
    S.D.c/6 * Z8.intensity A ≤ Product.curvature (tap S v (Glow.vec A)) := by
  refine le_trans ?_ (h.curvature i (Glow.vec A))
  rw [Grove.gain,Wave.cut_eq (flat_field q),field_intensity,← sub_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  rw [Arc.strength,Arc.α,← h.scale]
  linarith only [h.cold,Trunk.rate_min b,lower S.D]

end Keel
end HH
