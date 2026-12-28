module

public import Holstein.DrumSwing

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Wave
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {l j o : List E} {x y u v w : E} {a b c r s t k m R : ℝ}
    {U V W f g : E → ℝ} {P Q : E → ℝ≥0∞} {I J H : Submodule ℝ E}

variable {h : E → ℂ} {D : E}

theorem contract (p : Profile I k (k/16) f U) (e : Elastic U k R) (n : 0 ≤ R)
    (a : space j ≤ I) (b : basis j) (t : space l ≤ I) (u : basis l)
    (y : l.Perm (o++j)) (s : ‖D‖^2 ≤ k/10000) (d : Deflect l j h) (m : Cap h r) (x : E) :
    Fluct l U (avg j U (fun y => signal D y * h y)) x ≤
      3/5 * avg l U (fun y => ‖h y‖^2) x := by
  have q := ready p e n a b
  have z := ready p e n t u
  have w := fluct_bound z e n ((m.twist D).after q) (m.sq.after q)
    (q.nonneg fun _ => sq_nonneg _) (swing p a q t s d m) x
  rwa [tower_real z q y m.sq] at w

theorem unit_cost (p : Ready l U) (i : Stiff (space l) k U) (z : Twin U U)
    (u : basis l) (a : ‖D‖^2 ≤ 2*k*s) (b : 0 ≤ s) (c : s ≤ 1) :
    avg l U (fun y => ‖signal D y - 1‖^2) 0 ≤ 16*s := by
  let g (y : E) := 1-cos (inner ℝ D y)
  have o (y) : 0 ≤ g y := sub_nonneg.mpr (cos_le_one _)
  have h : Cap g 2 := by
    refine ⟨by unfold g;fun_prop,fun y => ?_⟩
    rw [Real.norm_of_nonneg (o _)]
    unfold g;linarith only [neg_one_le_cos (inner ℝ D y)]
  have j := i.defect_bound z u D a b c p.cont
  have b₁ : avg l U g 0 ≤ 8*s := by
    rw [p.real_of h o]
    have y := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (b:=ENNReal.ofReal (8*s)*flux (reduce l U) 0)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) j)
      (exp_pos (reduce l U 0)).le
    rw [flux,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ 8*s),
      ENNReal.toReal_ofReal (exp_pos _).le,mul_left_comm,← Real.exp_add,add_neg_cancel,
      Real.exp_zero,mul_one] at y
    exact y
  have e (y) : ‖signal D y - 1‖^2 = 2*g y := by
    simpa [signal,g] using spin_dist (inner ℝ D y) 0
  simp only [avg,e,integral_const_mul]
  unfold avg at b₁
  linarith only [b₁]

end Drum
end HH
