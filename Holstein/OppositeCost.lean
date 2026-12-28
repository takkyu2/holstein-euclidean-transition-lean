module

public import Holstein.OppositeFlip

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}
variable {d N L : ℕ} [NeZero L] [NeZero N]
variable {E : Correction d N L} {u v : ℝ}
variable (p : Meeting c H x y s)
open scoped Classical
open Gas Web
variable {w : ℝ} {b : d ≤ 3} {A : Finset (Z8.Box d L)} {o i j : Z8.Box d L}
    {z : Config d N L} {φ : Z8.Box d L → Bool}

omit [NeZero N] in
theorem mirror_cost (E : Correction d N L) (v w : ℝ) (i j : Spin N) :
    (ensemble p E v).cost (mirror w N i) (mirror w N j) = (ensemble p E v).cost i j := by
  unfold mirror
  split
  · exact edge_flip p _ _
  · exact edge_turn p _ _

omit [NeZero N] in
theorem mixed_cost (E : Correction d N L) (v : ℝ) (i j : Spin N)
    (a : ¬ opposite w i.1) (k : ¬ opposite w j.1) (l r : Bool) :
    (ensemble p E v).cost (if l then mirror w N i else i) (if r then mirror w N j else j) =
      (ensemble p E v).cost i j := by
  by_cases h : 0 < w
  · simp only [opposite,h,ite_true,not_not] at a k
    have e : mirror w N i = i := by simp [mirror,h,flip,a,swap];rw [← a]
    have y : mirror w N j = j := by simp [mirror,h,flip,k,swap];rw [← k]
    simp [e,y]
  simp only [opposite,h,ite_false] at a k
  cases l <;> cases r <;> simp [mirror,h,ensemble,penalty,leading,turn,a]

omit [NeZero N] in
theorem repaint_cost (E : Correction d N L) (v : ℝ)
    (a : Web.ConstantOn (grid b L).stars (troubled w z ∪ A) φ)
    (i t : Z8.Box d L) (k : t ∈ axes d L) :
    (ensemble p E v).cost (repaint w φ z i) (repaint w φ z (i+t)) =
      (ensemble p E v).cost (z i) (z (i+t)) := by
  have y : i+t ∈ (grid b L).stars i :=
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ k))
  unfold repaint
  by_cases l : φ i = φ (i+t)
  · rw [l]
    split
    · exact mirror_cost p _ _ _ _ _
    rfl
  apply mixed_cost p
  · exact fun r => l (a i (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,r⟩)) i
      ((grid b L).center _) _ y)
  · exact fun r => l (a (i+t) (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,r⟩)) i
      ((grid b L).sym y) _ ((grid b L).center _))

end Tri
end HH
