module

public import Holstein.MeltField

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Melt

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea
open Mode
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}
variable {i j : Roads d L} {r : List (Roads d L)}
    {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {r₀ : Roads d L → Mode} {R : Glow.Field d L → ℝ}

omit [NeZero L] in
theorem factor (a : cyclic R) (τ : ℝ) (p : Roads d L → Mode)
    (O : Glow.Field d L → ℝ≥0∞) (G F : Glow.Field d L)
    (σ : Roads d L → Bool) (w : Roads d L → ℤ) :
    layerTerm (Arc.strength τ) (energy τ R p) O (polar (centers p G) σ) (index d L w) F =
      readings R O F * ∏ e, line τ (p e) (F e - Arc.step (w e)) (G e) (σ e) := by
  unfold layerTerm readings line
  rw [← pos_sum, mul_assoc,← pos_add]
  refine congrArg (O F * ·) (congrArg Rail.pos ?_)
  rw [drift,energy,a F]
  simp only [Wave.base,EuclideanSpace.norm_sq_eq,PiLp.inner_apply,
    Real.inner_apply,Real.norm_eq_abs,sq_abs,mul_sum,index_value,polar_value,quad,
    sum_neg_distrib,sum_add_distrib,sum_sub_distrib]
  ring

omit [NeZero L] in
theorem expand_lines (a : cyclic R) (τ : ℝ) (p : Roads d L → Mode)
    (O : Glow.Field d L → ℝ≥0∞) (G F : Glow.Field d L) :
    marks τ p G * Sea.spread (Arc.strength τ) (energy τ R p) (centers p G) O F =
      readings R O F * forms τ p G F := by
  let f (e : Roads d L) (b : Bool) (n : ℤ) := line τ (p e) (F e-Arc.step n) (G e) b
  have t (σ : Roads d L → Bool) :
      (∑' w : Roads d L → ℤ, ∏ e, f e (σ e) (w e)) = ∏ e, ∑' n, f e (σ e) n :=
    Rail.expand (fun e => f e (σ e))
  unfold Sea.spread
  simp_rw [factor a, ENNReal.tsum_mul_left]
  change marks τ p G * (readings R O F *
    ∑' σ : Roads d L → Bool, ∑' w : Roads d L → ℤ, ∏ e, f e (σ e) (w e)) = _
  simp_rw [t]
  rw [Rail.expand (fun e b => ∑' n, f e b n),mul_left_comm]
  unfold forms sample
  rw [prod_mul_distrib]
  rfl

end Melt
end HH
