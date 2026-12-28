module

public import Holstein.ArcTail

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

def band := Set.Ioc (-π) π
def step (n : ℤ) := (n:ℝ)*(2*π)
def strip (n : ℤ) := Set.Ioc (-π + step n) (π + step n)
theorem strip_univ : (⋃ n : ℤ, strip n) = Set.univ := by
  have h (n : ℤ) : strip n =
      Set.Ioc (-π+n • (2*π)) (-π+(n+1) • (2*π)) := by
    rw [strip,step,zsmul_eq_mul,zsmul_eq_mul,Int.cast_add,Int.cast_one]
    congr 1;ring
  simp_rw [h]
  exact iUnion_Ioc_add_zsmul (by positivity) _

theorem strip_stop {n m : ℤ} (h : n < m) : Disjoint (strip n) (strip m) := by
  have k : (n:ℝ)+1 ≤ m := by exact_mod_cast (Int.add_one_le_of_lt h)
  have w := mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ 2*π)
  exact Set.disjoint_left.mpr fun _ u v => by
    unfold strip step at u v
    linarith only [w,u.2,v.1]

theorem arc_sum (h : Integrable f) :
    HasSum (fun n : ℤ => ∫ y in band, f (y+step n)) (mass f) := by
  have j (n : ℤ) : (∫ y in band, f (y+step n)) = ∫ y in strip n, f y := by
    rw [band,strip,← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
      intervalIntegral.integral_comp_add_right,intervalIntegral.integral_of_le (by linarith [pi_pos])]
  simp_rw [j]
  rw [mass,← setIntegral_univ,← strip_univ]
  refine hasSum_integral_iUnion (fun n => measurableSet_Ioc) ?_ h.integrableOn
  intro i j t
  exact (lt_or_gt_of_ne t).elim strip_stop fun l => (strip_stop l).symm

theorem G_step (x : ℝ) (n : ℤ) : G (x + step n) = G x := by
  rw [step,← zsmul_eq_mul]
  exact (show Function.Periodic G (2*π) from G_period).zsmul n x

end Arc
end HH
