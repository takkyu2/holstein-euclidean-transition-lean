module

public import Holstein.PeriodSite

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d N L : ℕ} [NeZero N] [NeZero L]


open Wall Wall.Model Tri

omit [NeZero N] in
theorem losses (h : 3 ≤ L) (D : Junction) (E : Tri.Correction d N L) (u : ℝ)
    (x : Tri.Config d N L) :
    let M := ensemble D.meet E u
    ∑ p ∈ M.inner univ, M.expense x p =
      (∑ i, d * self D (x i).1) - totalW D x := by
  intro M
  have k : Function.Injective (fun i : Fin d => (Z8.delta i true : Sites d L)) :=
    fun _ _ e => (Z8.delta_inj h e).1
  rw [full_inner,links,sum_product]
  change (∑ i, ∑ j ∈ axes d L, M.expense x (i,j)) = _
  simp_rw [axes,sum_image k.injOn]
  rw [← count_both (fun i => self D (x i).1),totalW,← sum_sub_distrib,Fintype.sum_prod_type]
  rfl

omit [NeZero N] in
theorem score (h : 3 ≤ L) (D : Junction) (E : Tri.Correction d N L) (u : ℝ)
    (x : Tri.Config d N L) :
    (ensemble D.meet E u).energy univ x =
       (∑ i, (u * Wall.Model.signal (x i).1 - d * self D (x i).1)) +
       totalW D x + ∑ i, E u (shiftSite i x) := by
  rw [Wall.Model.energy,losses h D]
  simp only [bodies,ensemble,shiftSite,add_zero,sum_add_distrib,sum_sub_distrib]
  ring

omit [NeZero L] in
theorem ledger (R : Run) (r : R.D.r = Ratio d R.D.c R.D.x R.D.y R.D.s)
    (x : Tri.Config d N L) (u : ℝ) :
    massW R (u / slope R.D) x =
      exp (size (Sites d L) * (offsetW R N d + fieldBase R.D*u) +
        ∑ i, (u * Wall.Model.signal (x i).1 - d * self R.D (x i).1)) := by
  simp only [massW,site_weight R r,← Real.exp_sum,sum_sub_distrib,sum_add_distrib,
    sum_const,nsmul_eq_mul,card_univ,size]
  congr 1
  ring

end Period
end HH
