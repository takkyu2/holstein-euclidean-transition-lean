module

public import Holstein.Curvature

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Product
variable {f : ℂ → ℂ} {a b : ℝ}

theorem maximum {g : ℝ → ℝ} (d : Differentiable ℝ g)
    (u : ∀ᶠ t in 𝓝 0, g t ≤ g 0) (e : HasDerivAt (deriv g) a 0) : a ≤ 0 := by
  by_contra! h
  have m : IsLocalMax g 0 := u
  have s := e.tendsto_slope_zero_right.eventually (eventually_gt_nhds h)
  obtain ⟨x,hx,z⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (s.and (u.filter_mono nhdsWithin_le_nhds))
  obtain ⟨y,l,r⟩ := exists_between (show 0 < x from hx)
  obtain ⟨w,p,q⟩ := exists_deriv_eq_slope g l d.continuous.continuousOn d.differentiableOn
  have i := (z (show w ∈ Set.Ioo 0 x from ⟨p.1,p.2.trans r⟩)).1
  have j : g y ≤ g 0 := (z ⟨l,r⟩).2
  have k : deriv g w ≤ 0 := by
    rw [q]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr j) (by linarith)
  change 0 < w⁻¹ • (deriv g (0+w) - deriv g 0) at i
  rw [zero_add,m.deriv_eq_zero,sub_zero,smul_eq_mul] at i
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr p.1.le) k)) i

end Keel
end HH
