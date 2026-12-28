module

public import Holstein.ColorShadow
public import Holstein.EventSum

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
variable {t r : Z8.Box d L}

omit [NeZero N] in
theorem outside (m : 2 ≤ d)
    (l : (ensemble p E v).Lane (openBox d L) t r)
    (z : Config d N L) (q : ¬ limited p E u v t z) :
    size (Z8.Box d L) / 2 ≤ excess (v-u) z ∨
    size (Z8.Box d L) / L * (1/2) ≤ ∑ A ∈ (ensemble p E v).plates (minority (v-u) z),
      (ensemble p E v).portion t A := by
  let M := ensemble p E v
  let W := minority (v-u) z
  let D := M.shadowed t W
  unfold limited at q
  push Not at q
  obtain ⟨i,a,b⟩ := q
  have h : size (Z8.Box d L) ≤ excess (v-u) z + D.card := by
    have w (j) : (1:ℝ) ≤ W j + (if j ∈ D then 1 else 0) := by
      by_cases s : j ∈ D
      · simp only [ite_eq_left s,minority,strain,W]
        split <;> norm_num
      rw [ite_eq_right s,add_zero,← M.exterior (z:=W) rfl m l b s]
      exact (ite_eq_left a).ge
    have k := sum_le_sum (s:=univ) fun j _ => w j
    rw [sum_add_distrib,← sum_filter,show univ.filter (· ∈ D) = D by ext;simp] at k
    simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at k
    exact k
  refine or_iff_not_imp_left.mpr fun y => le_trans ?_ (M.coverage t W i b)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by unfold D at *;linarith only [y,h]) (Nat.cast_nonneg _)

end Tri
end HH
