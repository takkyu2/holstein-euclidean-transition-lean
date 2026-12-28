module

public import Holstein.ReverseDial
public import Holstein.OppositeInvariance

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


def invert (φ : Z8.Box d L → Bool) (z : Config d N L) : Config d N L :=
  fun i => if φ i then rewind (z i) else z i

omit [NeZero L] [NeZero N] in
theorem inv_color (φ : Z8.Box d L → Bool) (z : Config d N L) (i) :
    (invert φ z i).1 = (z i).1 := by
  unfold invert;split <;> rfl

omit [NeZero N] in
theorem rev_cost (E : Correction d N L) (v : ℝ) (i j : Spin N) :
    (ensemble p E v).cost (rewind i) (rewind j) = (ensemble p E v).cost i j := by
  simp only [ensemble,penalty,both_rev,leading,Real.cos_neg]
  rfl

omit [NeZero N] in
theorem invert_cost (w₀ : w ≤ 0) (E : Correction d N L) (v : ℝ)
    (a : Web.ConstantOn (grid b L).stars (troubled w z ∪ A) φ)
    (i t : Z8.Box d L) (k : t ∈ axes d L) :
    (ensemble p E v).cost (invert φ z i) (invert φ z (i+t)) =
      (ensemble p E v).cost (z i) (z (i+t)) := by
  have y : i+t ∈ (grid b L).stars i :=
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ k))
  unfold invert
  by_cases l : φ i = φ (i+t)
  · rw [l]
    split
    · exact rev_cost p _ _ _ _
    rfl
  have d : (z i).1 ≠ .sc := by
    intro m
    have y₀ : opposite w (z i).1 := by simp [opposite,m,not_lt_of_ge w₀]
    exact l (a i (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,y₀⟩)) i ((grid b L).center _) _ y)
  split_ifs <;> simp [rewind,ensemble,penalty,leading,d]

omit [NeZero N] in
theorem plain_invert (w₀ : w ≤ 0) (v : ℝ)
    (g : Web.ConstantOn (grid b L).stars (troubled w z ∪ A) φ) :
    plain p v (invert φ z) = plain p v z := by
  let E₀ : Correction d N L := fun _ _ => 0
  let M := ensemble p E₀ v
  have l (i) : M.site (shiftSite i (invert φ z)) = M.site (shiftSite i z) := by
    simp only [M,ensemble,E₀,shiftSite,add_zero,inv_color]
  have r (e) (a : e ∈ M.links) :
      M.expense (invert φ z) e = M.expense z e :=
    invert_cost p w₀ E₀ v g _ _ (mem_product.mp a).2
  change M.energy _ _ = M.energy _ _
  rw [Wall.Model.energy,Wall.Model.energy,full_inner,bodies,bodies,
    sum_congr (s₁:=univ) rfl (fun i _ => l i),sum_congr rfl r]

end Tri
end HH
