module

public import Holstein.KeelOrigin
public import Holstein.KeelBend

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

omit [NeZero L] in
theorem probe (F : Glow.Field d L) (k : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, Wick.Tiny (t • F) ∧ Trunk.Probe k (t • F) := by
  have x : Tendsto (fun t : ℝ => t • F) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t • F) by fun_prop).tendsto 0
  have v (q : ℝ) : ∀ᶠ t : ℝ in 𝓝 0, q * ‖t • F‖^2 < 1 :=
    (isOpen_lt (show Continuous (fun t : ℝ => q * ‖t • F‖^2) by fun_prop)
      (continuous_const (y:=(1:ℝ)))).mem_nhds (by simp)
  filter_upwards [x.eventually Wick.small_field,v k,v (Grove.unit (8192*L))] with t u g w
  exact ⟨u,g.le,w.le⟩

include h in
theorem Rich.curvature (i : 0 < S.t) (F : Glow.Field d L) :
    2*(Grove.gain (Arc.strength τ) F-6*‖F‖^2) ≤ Product.curvature (tap S v F) := by
  have a : Differentiable ℂ (tap S v F) :=
    Product.finite_diff _ _ _ _ (Product.peierls_holo (Bend.attach F S.m)) (fun _ => 1) _
  have t : 0 < Product.onReal (tap S v F) 0 := by rw [h.origin i];exact Macro.part_pos _ _
  refine bend a (fun _ => Product.even_cut ..) t ?_
  filter_upwards [probe F (Arc.strength τ)] with u p
  have z := h.sector i p.1 p.2
  rw [h.origin i]
  simp only [Grove.gain,Wave.cut_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at z ⊢
  linarith only [z]

end Keel
end HH
