module

public import Holstein.TriLocal

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

def arc (b n : ℕ) [NeZero b] (i : Fin n) : Spin (b*n) :=
  (.sc,false,⟨i, i.isLt.trans_le (by simpa using Nat.mul_le_mul_right n (show 1 ≤ b from NeZero.pos b))⟩)

theorem arc_inj (b n : ℕ) [NeZero b] : Function.Injective (arc b n) :=
  fun _ _ e => Fin.ext (congrArg (fun z : Spin (b*n) => z.2.2.val) e)

theorem arc_bounds (b n : ℕ) [NeZero b] [NeZero n] (i : Fin n) :
    arg (arc b n i).2 ∈ Set.Icc 0 (π / b) := by
  simp only [arg,arc,Bool.false_eq_true,↓reduceIte,add_zero,Nat.cast_mul]
  refine ⟨by positivity,?_⟩
  have a : 0 < (b:ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  have k₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [div_le_div_iff₀ (mul_pos a k₀) a]
  have k : (i.val:ℝ) ≤ n := by exact_mod_cast i.isLt.le
  rw [← mul_assoc π, mul_right_comm π (b:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k pi_pos.le)
    (Nat.cast_nonneg _)

def Tight (b : ℕ) (r : ℝ) := ∀ z : ℝ, |z| ≤ π / b → 1-cos z ≤ r

theorem narrow {r : ℝ} (f : 0 < r) : ∃ b : ℕ, 0 < b ∧ Tight b r := by
  have t : Tendsto (fun n : ℕ => π / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have v : Continuous (fun x : ℝ => 1-cos x) := by fun_prop
  obtain ⟨δ,g,h⟩ := Metric.eventually_nhds_iff.mp
    ((v.tendsto 0).eventually (gt_mem_nhds (show 1-cos 0 < r by simpa using f)))
  obtain ⟨b,q,p⟩ := ((eventually_gt_atTop 0).and (t.eventually (gt_mem_nhds g))).exists
  refine ⟨b,q,fun z w => le_of_lt (h (y:=z) ?_)⟩
  rw [Real.dist_eq,sub_zero]
  exact w.trans_lt p

end Tri
end HH
