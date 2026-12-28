module

public import Holstein.VacCharge
public import Holstein.PairLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Vacancy

open Heat Flow Matrix Word Kubo
variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}
    {x : Site X} {e : Edge X} {b : Bool}

variable [Nonempty X]

theorem account (u : Frame w t U) (i : Basis X K) :
    (∑ x : Site X, localCharge x (U i)) = vol X * density i := by
  rw [show (∑ x : Site X, localCharge x (U i)) = mean (U i) total from
    (mean_sum (U i) fun x j => charge (j x)).symm]
  rw [← density_mean u i]
  simp only [mean,density_total,vol,Finset.mul_sum,mul_assoc]

theorem finite (z : Rows w D) (b : 0 ≤ β) (u : Frame w t U) (μ : ℝ) :
    Heat.average (ham K w t μ) U β density ≤ 1 - deficit (β * price D t μ) := by
  have h := sum_le_sum (s:=univ) fun x _ => warm_site z b (u.eigen μ) x
  rw [sum_const_univ,size_sites,
    ← Z8.average_sum _ _ _ (fun i x => localCharge x (U i))] at h
  simp only [account u,av_scale] at h
  exact le_of_mul_le_mul_left h (vol_pos X)

theorem strict (z : Budget w D) (b : 1 ≤ β) (t μ : ℝ) :
    0 < deficit (β * price D t μ) ∧
      meanCharge w t β μ ≤ 1 - deficit (β * price D t μ) := by
  have p := zero_le_one.trans b
  refine ⟨deficit_pos (mul_nonneg p (price_nn (zero_le_one.trans z.1) t μ)),?_⟩
  choose R q using fun K => exists_frame K w t
  exact le_of_tendsto (moment_limit z b q μ id)
    (Eventually.of_forall fun K => finite z.2.1 p (q K) μ)

end Vacancy
end HH
