module

public import Holstein.SmallEigen
public import Holstein.PlaneSum

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Word Matrix Heat Flow

variable {d m L K R : ℕ} [NeZero m] [NeZero L] {β t μ u : ℝ}


omit [NeZero m] in
theorem planar_rows {M : Op (Site (Index 2 m L))} (q : u ≤ 1)
    (h : ∀ i j, |M i j| ≤ envelope2 u (sep j.2.1 i.2.1)) (i) :
    ∑ j, |M i j| ≤ 32 * envelope2 u L * vol (Index 2 m L) := by
  refine (sum_le_sum fun j _ => h i j).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,sum_const,nsmul_eq_mul,card_univ,← Finset.mul_sum,
    Fintype.card_bool]
  rw [vol,size_prod]
  have a := box_price i.2.1 q
  unfold size at a ⊢
  push_cast
  linarith only [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (Fintype.card (Fin m):ℝ))]

omit [NeZero m] in
theorem next_ev (q : u ≤ 1) {M : Op (Site (Index 2 m L))} (s : Mᵀ = M)
    (h : ∀ i j, |M i j| ≤ envelope2 u (sep j.2.1 i.2.1)) (v : Vec (Site (Index 2 m L))) :
    ev v M ≤ 32 * envelope2 u L * vol (Index 2 m L) * mass v :=
  small_ev s (planar_rows q h) v

theorem envelope_zero (q : 0 < u) :
    Tendsto (fun r : ℕ => 32 * envelope2 u r) atTop (𝓝 0) := by
  have a : Tendsto (fun r : ℕ => (r:ℝ)+1) atTop atTop :=
    by simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
  simpa only [envelope2,mul_zero,Function.comp_def] using
    (((tendsto_rpow_neg_atTop q).comp a).const_mul (exp u)).const_mul 32

end Z8
end HH
