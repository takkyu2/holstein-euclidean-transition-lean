module

public import Holstein.ArcPotential

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem cost_der (x : ℝ) : HasDerivAt cost (sin x) x := by
  rw [show sin x = - -sin x by ring];exact (Real.hasDerivAt_cos x).const_sub 1

theorem excess_t (x y : ℝ) :
    HasDerivAt (excess x) (y*(-cos (x+y))) y := by
  convert ((cost_der (x+y)).comp_const_add x y |>.sub_const (cost x)).sub
    ((hasDerivAt_id' y).mul ((Real.hasDerivAt_sin (x+y)).comp_const_add x y)) using 1
  all_goals first | rfl | ring

theorem prime_t (x y : ℝ) :
    HasDerivAt (prime x) (y*sin (x+y)) y := by
  convert ((Real.hasDerivAt_sin (x+y)).comp_const_add x y |>.sub_const (sin x)).sub
    ((hasDerivAt_id' y).mul ((Real.hasDerivAt_cos (x+y)).comp_const_add x y)) using 1
  all_goals first | rfl | ring

theorem gap_t (x y : ℝ) :
    HasDerivAt (gap x) (y*(α-cos (x+y))) y := by
  convert (excess_t x y).add (((hasDerivAt_id' y).pow 2).const_mul (α/2)) using 1
  all_goals first | rfl | (norm_num;ring)

theorem gap_s (x y : ℝ) : HasDerivAt (fun s => gap s y) (prime x y) x := by
  exact ((((cost_der (x+y)).comp_add_const x y).sub (cost_der x)).sub
    (((Real.hasDerivAt_sin (x+y)).comp_add_const x y).const_mul y)).add_const _

theorem prime_s (x y : ℝ) :
    HasDerivAt (fun s => prime s y) (-excess x y) x := by
  convert (((Real.hasDerivAt_sin (x+y)).comp_add_const x y).sub (Real.hasDerivAt_sin x)).sub
    (((Real.hasDerivAt_cos (x+y)).comp_add_const x y).const_mul y) using 1
  all_goals first | rfl | (unfold excess cost;ring)

end Arc
end HH
