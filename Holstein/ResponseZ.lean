module

public import Holstein.FluxLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix

open Product

variable {d m L : ℕ} [NeZero m] [NeZero L] {t c : ℝ}

/-- Curvature of the physical free energy, before dividing by the squared
amplitude of the prescribed profile of pair phases. -/
def response (w : Edge (Index d m L) → ℝ) (t μ β : ℝ) (A : Edge (Index d m L) → ℝ) :=
  deriv (deriv (fun s => action (crystalZ w t μ β A) s / β)) 0

omit [NeZero m] [NeZero L] in
theorem physical_response (w : Edge (Index d m L) → ℝ) (t μ β : ℝ)
    (A : Edge (Index d m L) → ℝ) :
    response w t μ β A = curvature (crystalZ w t μ β A) / β := by
  let f := action (crystalZ w t μ β A)
  have e : deriv (fun s => f s / β) = fun s => deriv f s / β := funext fun _ => deriv_div_const β
  change deriv (deriv (fun s => f s / β)) 0 = deriv (deriv f) 0 / β
  rw [e,deriv_div_const]

theorem flux_limit (d m : ℕ) [NeZero m] (h : 3 ≤ L) (t μ : ℝ)
    {β : ℝ} (b : 0 < β) (A : Edge (Index d m L) → ℝ) :
    let w := wire d m L
    Tendsto (fun k => curvature (cutFlux w t μ β A k) / β) atTop
        (𝓝 (response w t μ β A)) ∧
      (∀ s : ℝ, (crystalZ w t μ β A s).im = 0) ∧
      (∀ s, 0 < onReal (crystalZ w t μ β A) s) ∧
      onReal (crystalZ w t μ β A) 0 = Heat.partition w t μ β := by
  have a := budget d m h
  refine ⟨?_,?_,positive_Z a t μ b A,?_⟩
  · rw [physical_response]
    exact (response_limit a t μ b A).div_const β
  · exact fun s => (real_Z a t μ b A s).1
  · rw [onReal,Complex.ofReal_zero,origin_Z a _ _ b,Complex.ofReal_re]

theorem z8_bound (d m : ℕ) [NeZero m] (l : 3 ≤ L)
    (p : 0 < t) (b : 2 ≤ beta c m t) (h : ℝ)
    {z : Hops (Index d m L)} {R : ℝ} (g : Allowed z R)
    {F : ∀ k, COp (Basis (Index d m L) k)} (f : Compatible F) :
    ‖traceC (wire d m L) t (field m t h) (beta c m t) z F‖ ≤
      exp ((c/(m*J)*(2048*(m+2*(d:ℝ))^2*R^2+|m*J*h|)+8)*vol (Index d m L)) := by
  have e : field m t h = t^2*(m*J*h) := by unfold field scale;ring
  have a : beta c m t * t^2 = c/(m*J) := by
    have i := J_pos
    unfold beta scale;field_simp
  rw [e,← a]
  exact full_bound (budget d m l) g p b _ f

end Z8
end HH
