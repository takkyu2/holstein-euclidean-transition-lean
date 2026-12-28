module

public import Holstein.DirectComplete

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Certify

open Word Matrix Heat Flow
open Z8
variable {d m L : ℕ} [NeZero m] [NeZero L] {β t μ : ℝ}

theorem operators : Euclidean.Operators := by
  refine ⟨fun X _ _ K e u => dressed_direction K e u,fun _ => Osc.bare_coeff,
    Osc.physical,?_⟩
  intro I f d A h
  exact ⟨complete h,fun U q s => ⟨kernel_by h q s,Z_eq h (complete h) q s⟩⟩

open Product

theorem actual {f : ℂ → ℂ} (a : Differentiable ℂ f) (q : ∀ z, f (-z) = f z)
    (p : onReal f 0 ≠ 0) (β : ℝ) :
    let E := fun x => action f x / β
    HasDerivAt E 0 0 ∧ HasDerivAt (deriv E) (deriv (deriv E) 0) 0 := by
  constructor
  · have e := ((along_real a 0).log p).neg.div_const β
    rw [Product.flat a q,zero_div,neg_zero,zero_div] at e
    exact e
  have w : deriv (fun x => action f x / β) = fun x => deriv (action f) x / β :=
    funext fun _ => deriv_div_const β
  rw [w]
  exact ((Product.second a q p).div_const β).differentiableAt.hasDerivAt

theorem flux (h : 3 ≤ L) (b : 0 < β) (A : Edge (Index d m L) → ℝ) :
    Euclidean.FluxLaw d m L t μ β A := by
  obtain ⟨y,i,p,z⟩ := flux_limit d m h t μ b A
  have a := peierls_entire (budget d m h) t μ b A
  have q := reflect_Z (wire d m L) t μ β A
  have r := actual a q (p 0).ne' β
  exact ⟨locally (budget d m h) (peierls_holo A) t μ b (compatible_one _),
    a,q,i,p,z,r.1,r.2,y⟩

end Certify
end HH
