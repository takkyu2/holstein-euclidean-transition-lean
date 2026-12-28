module

public import Holstein.KuboLine
public import Holstein.ReadState

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Kubo

open Heat Flow Matrix Word
variable {I : Type} [Fintype I] [DecidableEq I] {H U A B : Op I} {β s r : ℝ}

def band (H A : Op I) (β s : ℝ) :=
  trace (kernel H ((1-s)*β) * (Aᵀ * (kernel H (s*β) * A))) / Macro.part H β

def blend (H U : Op I) (β s : ℝ) (i j : I) :=
  weight H U ((1-s)*β) i * weight H U (s*β) j / Heat.Z H U β

theorem band_panel (a : Hᵀ = H) (u : Resolves H U) (A : Op I) (β s : ℝ) :
    band H A β s = panel U A (blend H U β s) := by
  have q (v : Vec I) (B : Op I) : ev v (Aᵀ * (B*A)) = ev (A *ᵥ v) B := by
    rw [ev_mul,transpose_transpose,← mulVec_mulVec];rfl
  rw [band,Macro.kernel_mix a u,Macro.kernel_mix a u,Moment.trace_mix,
    show Macro.part H β = Heat.Z H U β from Z_eq a (complete a) u _]
  simp only [q,mix_ev,panel,point,blend,Finset.mul_sum,Finset.sum_div,div_mul_eq_mul_div,mul_assoc]

theorem band_cont (a : Hᵀ = H) (A : Op I) (β : ℝ) : Continuous (band H A β) := by
  simp only [show band H A β = fun s => panel (frame H) A (blend H (frame H) β s) from
    funext (band_panel a (complete a) A β),panel,blend,weight]
  fun_prop

omit [DecidableEq I] in
theorem blend_le [Nonempty I] (H U : Op I) (β : ℝ) (h : s ∈ Set.Icc (0:ℝ) 1) (i j : I) :
    blend H U β s i j ≤ Heat.prob H U β i + Heat.prob H U β j := by
  rw [blend,Heat.prob,Heat.prob,← add_div]
  apply div_le_div_of_nonneg_right _ (Z_pos ..).le
  simp only [weight,← exp_add]
  rcases le_total (-β*ev (U i) H) (-β*ev (U j) H) with l|l
  · refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr h.2)]
  refine le_add_of_le_of_nonneg (exp_le_exp.mpr ?_) (exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left l h.1]

omit [DecidableEq I] in
theorem blend_ge [Nonempty I] (H U : Op I) (β : ℝ) (h : s ∈ Set.Icc (0:ℝ) 1) (i j : I) :
    Heat.prob H U β i - s * (Heat.prob H U β i - Heat.prob H U β j) -
      (s*(1-s)*β) * ((Heat.prob H U β i - Heat.prob H U β j) * energyDiff H U i j) ≤
    blend H U β s i j := by
  let d := energyDiff H U i j
  have w (i) := (prob_pos H U β i).le
  have a : (-(s*β*d)+1) * Heat.prob H U β i ≤ blend H U β s i j := by
    refine (mul_le_mul_of_nonneg_right (add_one_le_exp _) (w i)).trans_eq ?_
    rw [Heat.prob,blend,← mul_div_assoc,weight,weight,weight,← exp_add,← exp_add]
    unfold d energyDiff
    ring_nf
  have b : ((1-s)*β*d+1) * Heat.prob H U β j ≤ blend H U β s i j := by
    refine (mul_le_mul_of_nonneg_right (add_one_le_exp _) (w j)).trans_eq ?_
    rw [Heat.prob,blend,← mul_div_assoc,weight,weight,weight,← exp_add,← exp_add]
    unfold d energyDiff
    ring_nf
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h.2),
    mul_le_mul_of_nonneg_left b h.1]

end Kubo
end HH
