module

public import Holstein.KuboChord

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Kubo

open Heat Flow Matrix Word
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {K : ℕ}
    {w : Edge X → ℝ} {D t β μ ρ C S : ℝ}

theorem cut_upper (w : Edge X → ℝ) (t μ : ℝ) (h : 0 < β) (K : ℕ) :
    cut w t β μ K ≤ β * (vol X * squareAt w t β μ K + 2) := by
  have q := vol_pos X
  have j : IntegrableOn (strip w t β μ K) (Set.Ioo 0 1) :=
    (strip_cont _ _ _ _ _).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have a : IntegrableOn (fun _ : ℝ => squareAt w t β μ K + 2 / vol X)
      (Set.Ioo 0 1) := integrableOn_const (by simp [Real.volume_Ioo])
  have i := setIntegral_mono_on j a measurableSet_Ioo fun _ hs =>
    strip_upper w t β μ K (Set.Ioo_subset_Icc_self hs)
  rw [setIntegral_const] at i
  simp only [Measure.real,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,
    ENNReal.toReal_one,one_smul] at i
  refine le_trans (mul_le_mul_of_nonneg_left i (mul_pos h q).le) ?_
  rw [mul_assoc,mul_add (vol X),mul_div_cancel₀ _ q.ne']

variable (z : Budget w D) (b : 2 ≤ β) (g : Gibbs w t β μ ρ C S)
include z b g

theorem static_upper : susceptibility w t β μ ≤ β * (vol X * S + 2) :=
  le_of_tendsto_of_tendsto' (remove z (by linarith only [b]) t μ)
    ((((square_limit g).const_mul (vol X)).add_const _).const_mul _)
    (cut_upper w t μ (by linarith only [b]))

theorem both_static :
    |susceptibility w t β μ - β * (vol X * S)| ≤ β * toll D t μ β := by
  have p : 0 ≤ β := by linarith only [b]
  have k : 2 ≤ toll D t μ β := le_add_of_nonneg_right (mul_nonneg p (nonnegative z b t μ))
  rw [abs_le]
  constructor
  · linarith only [static_bound z b g]
  linarith only [static_upper z b g,mul_le_mul_of_nonneg_left k p]

theorem uniform {s : ℝ} (v : s ∈ Set.Ioo (0:ℝ) 1) :
    |vol X * physical w t β μ s - vol X * S| ≤ toll D t μ β := by
  have p : 0 ≤ β := by linarith only [b]
  have k : 2 ≤ toll D t μ β := le_add_of_nonneg_right (mul_nonneg p (nonnegative z b t μ))
  have y := interior z (show 1 ≤ β by linarith only [b]) t μ v
  have j := Set.Ioo_subset_Icc_self v
  have l := le_of_tendsto_of_tendsto' ((square_limit g).sub_const (toll D t μ β / vol X)) y
    (fun K => strip_lower z b t μ K j)
  have r := le_of_tendsto_of_tendsto' y ((square_limit g).add_const (2 / vol X))
    (fun K => strip_upper w t β μ K j)
  have u := vol_pos X
  rw [abs_le]
  constructor
  · have f := mul_le_mul_of_nonneg_left l u.le
    rw [mul_sub,mul_div_cancel₀ _ u.ne'] at f
    linarith only [f]
  have f := mul_le_mul_of_nonneg_left r u.le
  rw [mul_add,mul_div_cancel₀ _ u.ne'] at f
  linarith only [f,k]

end Kubo
end HH
