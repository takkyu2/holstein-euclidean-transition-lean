module

public import Holstein.KeelCurrent
public import Holstein.BendWeighted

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

def tap (S : Trial ρ₀) [NeZero S.m] (v : ℝ) (F : Glow.Field d L) :=
  Product.cutFlux (Z8.wire d S.m L) S.t (Z8.field S.m S.t (atU S v)) S.time
      (Bend.attach F S.m) S.K

omit [NeZero S.m] [NeZero N] in
theorem point_eq (S : Trial ρ₀) (v : ℝ) (D : Glow.Field d L) (t : Tri.Config d N L) :
    (point S v D t:ℂ) = (tray S (v / Period.slope S.D) t:ℂ) *
      Bend.entry S (streets d L) (fun e => (D e:ℂ)) (styleU S.D v ∘ t) := by
  rw [point,Complex.ofReal_mul,truth,sample,real]
  unfold tags
  simp only [styleU,style,Function.comp_def,Complex.ofReal_div]

omit [NeZero S.m] [NeZero N] in
theorem point_zero (S : Trial ρ₀) (v : ℝ) (t : Tri.Config d N L) :
    (point S v 0 t:ℂ) = (tray S (v / Period.slope S.D) t:ℂ) *
      Sew.read S (streets d L) (styleU S.D v ∘ t) := by
  rw [point_eq,← Bend.idle]
  simp only [PiLp.zero_apply,Complex.ofReal_zero]
  rfl

include h in
theorem Rich.sample (i : 0 < S.t) (F : Glow.Field d L) (a : ℝ) :
    Product.onReal (tap S v F) a = ∑ t : Tri.Config d N L, point S v (a • F) t := by
  unfold Product.onReal tap
  rw [Bend.tray_sum h.side _ _ _ _ i h.large,Bend.partitionQ,Complex.re_sum]
  refine sum_congr rfl fun t _ => ?_
  have e := congrArg Complex.re (point_eq S v (a • F) t)
  simp only [PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_re] at e
  exact e.symm

end Keel
end HH
