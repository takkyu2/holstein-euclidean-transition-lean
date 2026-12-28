module

public import Holstein.KeelJoint
public import Holstein.KeelPaid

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
variable [NeZero S.m] (s : Scene j N L b τ p S v)
include s

theorem Scene.twist (u : Wick.Tiny D) :
    total j N τ p S v 1 D = ENNReal.ofReal (∑ t : Tri.Config d N L, point S v D t) := by
  rw [total,Fintype.sum_prod_type,← Equiv.sum_comp (peel (Sites d L) N),Fintype.sum_prod_type,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sum_nonneg fun _ _ => s.nn ..)]
  exact sum_congr rfl fun a _ => s.partition a u

theorem Scene.gap (r : Grove.reads x y F) :
    total j N τ p S v (Wave.defect F) 0 =
      ENNReal.ofReal (∑ t : Tri.Config d N L, defect x y t * point S v 0 t) := by
  rw [total,Fintype.sum_prod_type,← Equiv.sum_comp (peel (Sites d L) N),Fintype.sum_prod_type,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (defect_nn ..) (s.nn ..))]
  exact sum_congr rfl fun a _ => s.angle a r

end Keel
end HH
