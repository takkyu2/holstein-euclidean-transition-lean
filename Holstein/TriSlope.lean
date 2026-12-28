module

public import Holstein.RidgeSlope

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}

variable (p : Meeting c H x y s) {d N L : ℕ} [NeZero N] [NeZero L]

theorem linear_payoff (d N L : ℕ) [NeZero L] (z : Wall.Dist (Config d N L))
    (u v a b : ℝ) (h : a+b = 1) :
    (pureCell p (a*u+b*v) d N L).payoff univ z =
      a*(pureCell p u d N L).payoff univ z + b*(pureCell p v d N L).payoff univ z := by
  have e (w) :
      (pureCell p (a*u+b*v) d N L).energy univ w =
      a*(pureCell p u d N L).energy univ w + b*(pureCell p v d N L).energy univ w := by
    rw [Model.full_energy,Model.full_energy,Model.full_energy,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    let f := shiftSite i w
    let G := ∑ t ∈ axes d L, penalty c x y s (gap (f 0) (f t)) (f 0).1 (f t).1
    change (a*u+b*v)*signal (f 0).1 + 0 - G =
      a*(u*signal (f 0).1 + 0 - G)+ b*(v*signal (f 0).1 + 0 - G)
    linear_combination G*h
  rw [payoff,payoff,payoff]
  rw [funext e,Wall.Dist.add,Wall.Dist.scale,Wall.Dist.scale]
  linear_combination -(info z univ)*h

theorem convex_price (hc : 1000000 ≤ c) (k : d ≤ 3) :
    ConvexOn ℝ (zone (32*c)) (limiting p d N) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro u j v g a b i l h
  have s := (convex_Icc _ _ : Convex ℝ (zone (32*c))) j g i l h
  simp only [smul_eq_mul] at s ⊢
  refine le_of_tendsto_of_tendsto' (pure_limit p hc k _ s)
    (((pure_limit p hc k u j).const_mul a).add ((pure_limit p hc k v g).const_mul b)) ?_
  intro n
  obtain ⟨z,w⟩ := (pureCell p (a*u+b*v) d N (n+3)).attain
  rw [linear_payoff _ _ _ _ _ _ _ _ _ h] at w
  apply le_of_mul_le_mul_left _ (size_pos (Z8.Box d (n+3)))
  linarith only [w,mul_le_mul_of_nonneg_left ((pureCell p u d N (n+3)).full_trial z) i,
    mul_le_mul_of_nonneg_left ((pureCell p v d N (n+3)).full_trial z) l]

end Tri
end HH
