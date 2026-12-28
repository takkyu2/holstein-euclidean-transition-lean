module

public import Holstein.VacuumC

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D R t μ β : ℝ}

def cutFlux (w : Edge X → ℝ) (t μ β : ℝ) (A : Edge X → ℝ) (K : ℕ) (s : ℂ) :=
  cutZ w t μ β (peierls A s) (fun _ => 1) K

theorem cut_real (w : Edge X → ℝ) (t μ β : ℝ) (A : Edge X → ℝ) (K : ℕ) (s : ℝ) :
    (cutFlux w t μ β A K s).im = 0 ∧
      exp (-β*μ*vol X) ≤ onReal (cutFlux w t μ β A K) s := by
  rw [onReal,cutFlux,cutZ,Matrix.one_mul]
  have h := real_heat K w t μ β A s
  refine ⟨?_,heat_lower (emptyC X K) _ h (empty_column w t μ β _)⟩
  rw [trace_square h,Complex.ofReal_im]

theorem real_Z (hw : Budget w D) (t μ : ℝ) (b : 0 < β) (A : Edge X → ℝ) (s : ℝ) :
    (crystalZ w t μ β A s).im = 0 ∧
      exp (-β*μ*vol X) ≤ onReal (crystalZ w t μ β A) s := by
  have y : Tendsto (fun k => cutFlux w t μ β A k s) atTop (𝓝 (crystalZ w t μ β A s)) :=
    (locally hw (peierls_holo A) t μ b (compatible_one X)).tendsto_at (Set.mem_univ _)
  have g := (Complex.continuous_im.tendsto _).comp y
  have h := (Complex.continuous_re.tendsto _).comp y
  exact ⟨tendsto_nhds_unique g (tendsto_const_nhds.congr fun k => (cut_real w t μ β A k s).1.symm),
    ge_of_tendsto h (Eventually.of_forall fun k => (cut_real w t μ β A k s).2)⟩

theorem positive_Z (hw : Budget w D) (t μ : ℝ) (b : 0 < β) (A : Edge X → ℝ) (s : ℝ) :
    0 < onReal (crystalZ w t μ β A) s :=
  (exp_pos _).trans_le (real_Z hw t μ b A s).2

theorem even_cut (w : Edge X → ℝ) (t μ β : ℝ) (A : Edge X → ℝ) (K : ℕ) (s : ℂ) :
    cutFlux w t μ β A K (-s) = cutFlux w t μ β A K s := by
  rw [cutFlux,cutFlux,cutZ,cutZ,Matrix.one_mul,Matrix.one_mul,
    reflect_heat,Matrix.exp_transpose,trace_transpose]

theorem response_limit (hw : Budget w D) (t μ : ℝ) (b : 0 < β) (A : Edge X → ℝ) :
    Tendsto (fun k => curvature (cutFlux w t μ β A k)) atTop
      (𝓝 (curvature (crystalZ w t μ β A))) := by
  exact curvature_limit (g:=cutFlux w t μ β A) (finite_diff w t μ β (peierls_holo A) (fun _ => 1))
    (even_cut w t μ β A)
    (peierls_entire hw t μ b A) (reflect_Z w t μ β A) (positive_Z hw t μ b A 0).ne'
    (locally hw (peierls_holo A) t μ b (compatible_one X))

end Product
end HH
