module

public import Holstein.OscClip

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Osc

open Heat Flow Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ C r : ℝ} {U : Op (Basis X K)}
    {A : ∀ k, Op (Basis X k)}

def normAt (C r : ℝ) := √(C*(r+1))

theorem limited (a : Linear A C) (h : 0 ≤ r) :
    Compression (fun k => (normAt C r)⁻¹ • clipped A r k) := by
  have p := a.pos
  have z : 0 < normAt C r := sqrt_pos.mpr (by positivity)
  constructor
  · intro k
    have f : Bnd (clipped A r k) (normAt C r) := by
      refine Bnd.of_sq z.le fun v => ?_
      rw [clipped,← mulVec_mulVec,normAt,sq_sqrt (by positivity),mul_assoc]
      exact (a.bound _ _).trans (mul_le_mul_of_nonneg_left (filter_cost h v) p.le)
    apply (f.smul _).mono
    rw [abs_of_pos (inv_pos.mpr z),inv_mul_cancel₀ z.ne']
  · intro k l g i j
    simp only [Matrix.smul_apply,clipped,keep,mul_diagonal,a.same g]
    have q : energy (grow g j) = energy j := rfl
    rw [q]

def intensityAt {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ) (t μ β : ℝ)
    (R A : ∀ k, Op (Basis X k)) (k : ℕ) :=
  Heat.average (ham k w t μ) (R k) β (fun i => mass (A k *ᵥ R k i))

variable [Nonempty X] {R : ∀ k, Op (Basis X k)}

theorem clipped_limit (a : Linear A C) (h : 0 ≤ r) (b : Budget w D)
    (p : 1 ≤ β) (f : ∀ k, Frame w t (R k)) (μ : ℝ) :
    ∃ z, Tendsto (intensityAt w t μ β R (clipped A r)) atTop (𝓝 z) := by
  have l := a.pos
  have j : 0 < normAt C r := sqrt_pos.mpr (by positivity)
  obtain ⟨z,v⟩ := hot_intensity (limited a h) b t μ p
  refine ⟨(normAt C r)^2*z,?_⟩
  refine ((v R f).const_mul (normAt C r ^2)).congr' (Eventually.of_forall fun k => ?_)
  simp only [smul_mulVec,mass_scale,av_scale,inv_pow,← mul_assoc]
  rw [mul_inv_cancel₀ (pow_ne_zero 2 j.ne'),one_mul]
  rfl

end Osc
end HH
