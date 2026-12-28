module

public import Holstein.Bulk

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Heat Set

variable {β : ℝ}

def rho (d m : ℕ) [NeZero m] (t β μ : ℝ) (n : ℕ) :=
  meanCharge (wire d m (n+3)) t β μ

theorem strict_press (d m : ℕ) [NeZero m] (hb : 1 ≤ β) (t : ℝ) (n : ℕ) :
    StrictConvexOn ℝ Set.univ (free (wire d m (n+3)) t β) := by
  have hw := budget d m (show 3 ≤ n+3 by omega)
  apply StrictMono.strictConvexOn_univ_of_deriv
  · exact continuous_iff_continuousAt.mpr fun x => (free_deriv hw hb t x).continuousAt
  · have e : deriv (free (wire d m (n+3)) t β) = meanCharge (wire d m (n+3)) t β :=
      funext fun x => (free_deriv hw hb t x).deriv
    rw [e]
    exact density_strict hw hb t

theorem convex (d m : ℕ) [NeZero m] (hb : 1 ≤ β) (t : ℝ) :
    ConvexOn ℝ Set.univ (bulk d m t β) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb' e
  have l := thermodynamic_limit d m hb t
  simp only [smul_eq_mul]
  exact le_of_tendsto_of_tendsto (l _) (((l x).const_mul a).add ((l y).const_mul b))
    (Eventually.of_forall fun n => (strict_press d m hb t n).convexOn.2 hx hy ha hb' e)

theorem even (d m : ℕ) [NeZero m] (hb : 1 ≤ β) (t x : ℝ) :
    bulk d m t β x = bulk d m t β (-x) := by
  have a := thermodynamic_limit d m hb t
  exact tendsto_nhds_unique ((a x).congr' (Eventually.of_forall fun n =>
    free_even (budget d m (show 3 ≤ n+3 by omega)) symmetry hb t x)) (a (-x))

theorem lip (d m : ℕ) [NeZero m] (hb : 1 ≤ β) (t : ℝ) :
    LipschitzWith 1 (bulk d m t β) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul]
  have a := thermodynamic_limit d m hb t
  exact le_of_tendsto ((a x).sub (a y)).abs (Eventually.of_forall fun n =>
    free_lip (budget d m (show 3 ≤ n+3 by omega)) hb t y x)

theorem slope_limit (d m : ℕ) [NeZero m] (hb : 1 ≤ β) (t x y : ℝ) :
    Tendsto (fun n => slope (free (wire d m (n+3)) t β) x y) atTop
      (𝓝 (slope (bulk d m t β) x y)) := by
  simp only [slope_def_field]
  exact ((thermodynamic_limit d m hb t y).sub
    (thermodynamic_limit d m hb t x)).div_const (y-x)

variable (d m : ℕ) [NeZero m] (t : ℝ)

theorem lower_read (hb : 1 ≤ β) {x y r : ℝ} (h : x < y)
    (q : r < slope (bulk d m t β) x y) :
    ∀ᶠ n in atTop, r < rho d m t β y n := by
  filter_upwards [(slope_limit d m hb t x y).eventually_const_lt q] with n a
  exact a.trans_le ((strict_press d m hb t n).convexOn.slope_le_of_hasDerivAt
    (Set.mem_univ _) (Set.mem_univ _) h (free_deriv (budget d m (by omega)) hb t y))

theorem upper_read (hb : 1 ≤ β) {x y r : ℝ} (h : x < y)
    (q : slope (bulk d m t β) x y < r) :
    ∀ᶠ n in atTop, rho d m t β x n < r := by
  filter_upwards [(slope_limit d m hb t x y).eventually_lt_const q] with n a
  exact lt_of_le_of_lt ((strict_press d m hb t n).convexOn.le_slope_of_hasDerivAt
    (Set.mem_univ _) (Set.mem_univ _) h (free_deriv (budget d m (by omega)) hb t x)) a

end Z8
end HH
