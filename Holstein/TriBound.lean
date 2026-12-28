module

public import Holstein.Plate

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}
variable {d N L : ℕ} [NeZero L]
variable {E : Correction d N L} {u v : ℝ}
variable (p : Meeting c H x y s)

theorem adjust (a : Small c E) (b : u ∈ zone (32*c)) (g : v ∈ zone (32*c)) :
    (ensemble p E u).Across (ensemble p E v) (u-v) (tolerance c) := by
  refine ⟨rfl,rfl,rfl,fun z => ?_⟩
  simp only [ensemble]
  convert a.diff u b v g z using 2
  ring

theorem costs (a : Small c E) (b : u ∈ zone (32*c))
    {B : ℝ} (r : 1+|u| ≤ B) (l : 32*c ≤ B) :
    (ensemble p E u).LocalBound B := by
  have e := abs_nonneg u
  refine ⟨by linarith,fun z => ?_,fun i j => (cost_limit p _ _ _).trans l,?_⟩
  · apply (abs_add_le _ _).trans
    have h : |u*signal (z 0).1| ≤ |u| := by unfold signal;split <;> simp [abs_nonneg]
    change |u*signal (z 0).1| + |E u z| ≤ B
    linarith only [h,r,a.norm u b z]
  · intro D z w t
    apply (collar p a b _ _ _ t).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

theorem sweep (hc : 1000000 ≤ c) (v : d ≤ 3) (a : Small c E) :
    Motion (ensemble p E) (32*c) (tolerance c) (tolerance c) := by
  have k : 0 ∈ zone (32*c) := by unfold zone rangeField;constructor <;> linarith
  refine ⟨costs p a k (by rw [abs_zero];linarith) le_rfl,?_,fun _ => rfl,
    fun _ f _ g => adjust p a f g,fun _ g => ⟨_,reflects p a g⟩,?_,(allowed hc).1.le⟩
  · exact ((ensemble p E 0).axis_count rfl).trans v
  · linarith [(allowed hc).2]

theorem cubic (hc : 1000000 ≤ c) (v : d ≤ 3) (a : Small c E) :
    Cubic (ensemble p E) (32*c) (1+rangeField (32*c)) (tolerance c) (tolerance c) := by
  refine ⟨sweep p hc v a,fun _ => rfl,fun _ b => ?_,fun _ g => ?_⟩
  · exact costs p a b (add_le_add le_rfl (abs_le.mpr b)) (by unfold rangeField;linarith)
  · exact ⟨_,_,_,_,_,control p a g,strong p hc,by linarith,le_rfl⟩

end Tri
end HH
