module

public import Holstein.OscStability

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Osc

open Heat Flow Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ C r : ℝ} {U : Op (Basis X K)}
    {A : ∀ k, Op (Basis X k)}

theorem close_limit {f : ℕ → ℝ} (B : ℝ)
    (h : ∀ r : ℝ, 1 ≤ r → ∃ g : ℕ → ℝ, (∃ z, Tendsto g atTop (𝓝 z)) ∧
      ∀ k, r*|f k-g k| ≤ B) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have p : 0 < ε/3 := by positivity
  let r := max 1 (B/(ε/3)+1)
  have a : 1 ≤ r := le_max_left ..
  have j : B < r*(ε/3) :=
    (div_lt_iff₀ p).mp ((lt_add_one _).trans_le (le_max_right ..))
  obtain ⟨g,⟨z,l⟩,v⟩ := h r a
  have b (k) : dist (f k) (g k) < ε/3 := by
    rw [Real.dist_eq]
    exact lt_of_mul_lt_mul_left ((v k).trans_lt j) (by linarith)
  obtain ⟨n,u⟩ := Metric.cauchySeq_iff.mp l.cauchySeq (ε/3) p
  refine ⟨n,fun i hi k hk => ?_⟩
  linarith only [b i,b k,u i hi k hk,dist_triangle (f i) (g i) (g k),
    dist_triangle_right (f i) (f k) (g k)]

variable [Nonempty X] {R : ∀ k, Op (Basis X k)}

theorem linear_limit (a : Linear A C) (b : Budget w D)
    (p : 2 ≤ β) (f : ∀ k, Frame w t (R k)) (μ : ℝ) :
    Tendsto (intensityAt w t μ β R A) atTop
      (𝓝 (limUnder atTop (intensityAt w t μ β R A))) :=
  close_limit (C*(4*allowance X D t μ + (16/β)*vol X + 1) + 4*C*second X D t μ β)
    fun r l => ⟨_,clipped_limit a (sq_nonneg r) b (by linarith : 1 ≤ β) f μ,
      close_means a l b p f μ⟩

end Osc
end HH
