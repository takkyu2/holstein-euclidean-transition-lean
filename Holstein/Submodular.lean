module

public import Holstein.Prediction

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

/-- Finite Gibbs inequality allowing zero mass in either vector.
The second vector must be positive on the support of the first. -/
theorem log_score {S : Type} [Fintype S] {r q : S → ℝ}
    (w : ∀ a, 0 ≤ r a) (v : ∀ a, 0 ≤ q a) (h : ∀ a, 0 < r a → 0 < q a)
    (g : ∑ a, r a = 1) (k : ∑ a, q a = 1) :
    ∑ a, r a * (log (q a) - log (r a)) ≤ 0 := by
  have b (a : S) : r a * (log (q a) - log (r a)) ≤ q a - r a := by
    rcases (w a).eq_or_lt with t|t
    · simpa only [← t,zero_mul,sub_zero] using v a
    have j := h a t
    rw [← log_div j.ne' t.ne']
    have e := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos j t)) t.le
    rwa [mul_sub,mul_div_cancel₀ _ t.ne',mul_one] at e
  exact (sum_le_sum fun i _ => b i).trans_eq (by rw [sum_sub_distrib,k,g,sub_self])

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S]

variable (p : Dist (V → S)) {A B : Finset V} {x y : V → S}

open scoped Classical


theorem decomposition (A : Finset V) (i : V) :
    info p (insert i A) - info p A = p.avg fun x => -log (forecast p A x i (x i)) := by
  rw [info,info,← p.sub]
  apply p.eq
  intro x hx
  rw [forecast,slice_insert,log_div (cyl_pos p _ hx).ne' (cyl_pos p _ hx).ne']
  ring

theorem forecast_refines (u : A ⊆ B) {x : V → S} (i : V) (a : S)
    (v : 0 < forecast p B x i a) : 0 < forecast p A x i a := by
  have l : slice p B x i a ≤ slice p A x i a :=
    p.prob_mono fun _ _ q => ⟨q.1.shrink u,q.2⟩
  have b : 0 < slice p A x i a := by
    by_contra! z
    exact v.not_ge (div_nonpos_of_nonpos_of_nonneg (l.trans z) (cyl_nn ..))
  exact div_pos b (b.trans_le (p.prob_mono fun _ _ q => q.1))

theorem diminishing (u : A ⊆ B) (i : V) :
    info p (insert i B) - info p B ≤ info p (insert i A) - info p A := by
  let g := fun (x : V → S) a => log (forecast p A x i a) - log (forecast p B x i a)
  have b : (p.avg fun x => g x (x i)) ≤ 0 := by
    rw [← condition p B]
    refine p.bound fun x hx => ?_
    have k : ∀ y, Same B x y → g y = g x := by
      intro y hy
      unfold g
      rw [forecast_same p hy.symm,forecast_same p (hy.symm.shrink u)]
    rw [cond_symbol p B x i k]
    exact log_score (forecast_nn p _ _ i) (forecast_nn p _ _ i) (forecast_refines p u i)
      (forecast_sum p B hx i) (forecast_sum p A hx i)
  rw [decomposition,decomposition,← sub_nonpos,← p.sub]
  exact (p.eq (g:=fun x => g x (x i)) (fun x _ => by unfold g;ring)).trans_le b

end Wall
end HH
