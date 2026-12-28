module

public import Holstein.DrumContract

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Wave
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f g h : X → ℂ} {a b c : ℝ}

structure RMS (μ : Measure X) (f : X → ℂ) (a : ℝ) : Prop where
  nn : 0 ≤ a
  mem : MemLp f 2 μ
  le : ∫ x, ‖f x‖^2 ∂μ ≤ a^2

theorem RMS.mono (p : RMS μ f a) (t : a ≤ b) : RMS μ f b :=
  ⟨p.nn.trans t,p.mem,p.le.trans (pow_le_pow_left₀ p.nn t 2)⟩

theorem RMS.sq (p : RMS μ f a) : Integrable (fun x => ‖f x‖^2) μ := by
  simp only [pow_two];exact p.mem.norm.integrable_mul p.mem.norm

theorem RMS.pair (p : RMS μ f a) (q : RMS μ g b) :
    ∫ x, ‖f x‖*‖g x‖ ∂μ ≤ a*b := by
  have m {F : X → ℂ} (t : MemLp F 2 μ) :
      MemLp (fun x => ‖F x‖) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat];exact t.norm
  have e := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => norm_nonneg (f x))
    (Eventually.of_forall fun x => norm_nonneg (g x)) (m p.mem) (m q.mem)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at e
  refine e.trans (mul_le_mul ?_ ?_ (sqrt_nonneg _) p.nn)
  · exact (sqrt_le_sqrt p.le).trans_eq (sqrt_sq p.nn)
  exact (sqrt_le_sqrt q.le).trans_eq (sqrt_sq q.nn)

theorem RMS.prod (p : RMS μ f a) (q : RMS μ g b) :
    ‖∫ x, f x*g x ∂μ‖ ≤ a*b :=
  (norm_integral_le_of_norm_le (show Integrable (fun x => ‖f x‖*‖g x‖) μ from
    p.mem.norm.integrable_mul q.mem.norm) (Eventually.of_forall fun _ =>
      (norm_mul ..).le)).trans (p.pair q)

theorem RMS.add (p : RMS μ f a) (q : RMS μ g b) :
    RMS μ (fun y => f y + g y) (a+b) := by
  have m : MemLp (fun y => f y + g y) 2 μ := p.mem.add q.mem
  have i : Integrable (fun x => ‖f x‖*‖g x‖) μ := p.mem.norm.integrable_mul q.mem.norm
  have t : Integrable (fun x => ‖f x + g x‖^2) μ := by
    simp only [pow_two];exact m.norm.integrable_mul m.norm
  refine ⟨add_nonneg p.nn q.nn,m,?_⟩
  have h (x) : ‖f x + g x‖^2 ≤ ‖f x‖^2 + ‖g x‖^2 + 2*(‖f x‖*‖g x‖) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans_eq (by ring)
  refine (integral_mono t ((p.sq.add q.sq).add (i.const_mul 2)) h).trans ?_
  erw [integral_add (p.sq.add q.sq) (i.const_mul 2),integral_add p.sq q.sq,integral_const_mul]
  linarith only [p.le,q.le,p.pair q]

theorem RMS.scale (p : RMS μ f a) (z : ℂ) : RMS μ (fun y => z*f y) (‖z‖*a) := by
  refine ⟨mul_nonneg (norm_nonneg _) p.nn,p.mem.const_mul _,?_⟩
  simp only [norm_mul,mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left p.le (sq_nonneg _)

theorem RMS.const [IsProbabilityMeasure μ] (z : ℂ) :
    RMS μ (fun _ => z) ‖z‖ := ⟨norm_nonneg _,memLp_const _,by simp⟩

theorem RMS.mean [IsProbabilityMeasure μ] (p : RMS μ f a) :
    ‖∫ x, f x ∂μ‖ ≤ a := by simpa using p.prod (RMS.const 1)

end Drum
end HH
