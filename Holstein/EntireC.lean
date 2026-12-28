module

public import Holstein.MatchC
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D R t μ β : ℝ} {z : ℂ → Hops X} {F : ∀ k, COp (Basis X k)}

def Holomorphic (z : ℂ → Hops X) :=
  ∀ e r, Differentiable ℂ (fun a => z a e r)

theorem finite_diff (w : Edge X → ℝ) (t μ β : ℝ) (a : Holomorphic z)
    (F : ∀ k, COp (Basis X k)) (K : ℕ) :
    Differentiable ℂ (fun s => cutZ w t μ β (z s) F K) := by
  have m (e : Edge X) : Differentiable ℂ (fun s => edgeC K e (z s e)) := by
    exact Differentiable.fun_sum fun r _ => Differentiable.fun_sum fun _ _ =>
      (a e r).fun_smul (differentiable_const _)
  have h : Differentiable ℂ (fun s => kineticC K w (z s)) :=
    Differentiable.fun_sum fun e _ => (m e).fun_const_smul _
  have y : Differentiable ℂ (fun s => generator K w t μ β (z s)) :=
    (differentiable_const _).add (((h.fun_const_smul t).add
      (differentiable_const _)).fun_const_smul β)
  exact heat_diff (F K) y

omit [DecidableEq X] in
theorem local_cap (a : Holomorphic z) (x : ℂ) :
    ∃ R, ∀ᶠ y in 𝓝 x, Allowed (z y) R := by
  let f := fun e : Edge X × Bool => ‖z x e.1 e.2‖
  let R := ∑ e, f e
  have g : 0 ≤ R := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨R+1,?_⟩
  have b : ∀ᶠ y in 𝓝 x, ∀ e r, ‖z y e r‖ ≤ R+1 := by
    refine eventually_all.mpr fun e => eventually_all.mpr fun r => ?_
    have v : ‖z x e r‖ ≤ R :=
      single_le_sum (f:=f) (fun _ _ => norm_nonneg _) (mem_univ (e,r))
    exact ((a e r).continuous.continuousAt.norm.eventually
      (ge_mem_nhds (v.trans_lt (lt_add_one _))))
  exact b.mono fun _ h => ⟨by positivity,h⟩

theorem locally (hw : Budget w D) (a : Holomorphic z) (t μ : ℝ) (b : 0 < β)
    (f : Compatible F) :
    TendstoLocallyUniformlyOn (fun k s => cutZ w t μ β (z s) F k)
      (fun s => traceC w t μ β (z s) F) atTop Set.univ := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε p x _
  obtain ⟨R,g⟩ := local_cap a x
  refine ⟨{y | Allowed (z y) R},mem_nhdsWithin_of_mem_nhds g,?_⟩
  filter_upwards [uniform_limit hw R t μ b p] with k i y h
  exact (dist_comm ..).trans_lt (i (z y) h F f)

theorem entire (hw : Budget w D) (a : Holomorphic z) (t μ : ℝ) (b : 0 < β)
    (f : Compatible F) :
    Differentiable ℂ (fun s => traceC w t μ β (z s) F) :=
  differentiableOn_univ.mp ((locally hw a t μ b f).differentiableOn
    (Eventually.of_forall fun k => (finite_diff w t μ β a F k).differentiableOn) isOpen_univ)

theorem derivatives {g : ℕ → ℂ → ℂ} {q : ℂ → ℂ}
    (d : ∀ k, Differentiable ℂ (g k))
    (p : TendstoLocallyUniformlyOn g q atTop Set.univ) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun k => deriv^[n] (g k)) (deriv^[n] q) atTop Set.univ := by
  have a (m k : ℕ) : Differentiable ℂ (deriv^[m] (g k)) := by
    induction m with
    | zero => exact d k
    | succ m ih => rw [Function.iterate_succ_apply']; exact ih.deriv
  induction n with
  | zero => exact p
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.deriv (Eventually.of_forall fun k => (a n k).differentiableOn) isOpen_univ

theorem trace_derivatives (hw : Budget w D) (a : Holomorphic z) (t μ : ℝ) (b : 0 < β)
    (f : Compatible F) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun k => deriv^[n] (fun s => cutZ w t μ β (z s) F k))
      (deriv^[n] (fun s => traceC w t μ β (z s) F)) atTop Set.univ :=
  derivatives (finite_diff _ _ _ _ a _) (locally hw a t μ b f) n

end Product
end HH
