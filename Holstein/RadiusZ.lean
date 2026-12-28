module

public import Holstein.CellRotate

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X]


def radius (i : GroupState X) := √(topZ i ^ 2 - totalZ i ^ 2)
def bloch (i : GroupState X) : Cell.Spin := (totalZ i / size X,radius i / size X)
def loss (X : Type) [Fintype X] := 4 / √(size X) + 4 / size X
def widen (i : GroupState X) := (radius i + 2 * √(size X))/2

theorem top_nn (i : GroupState X) : 0 ≤ topZ i := (abs_nonneg _).trans (covers i)
theorem radius_nn (i : GroupState X) : 0 ≤ radius i := sqrt_nonneg _
theorem radius_sq (i : GroupState X) : radius i ^ 2 = topZ i ^ 2 - totalZ i ^ 2 := by
  rw [radius,sq_sqrt (sub_nonneg.mpr _)]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (covers i) 2

theorem radius_le (i : GroupState X) : radius i ≤ size X := by
  apply le_trans _ (top_bound i)
  nlinarith [radius_sq i,sq_nonneg (totalZ i),top_nn i]

theorem r_limit (i : GroupState X) : √(rSq i) ≤ widen i := by
  have f := top_bound i
  have g := (abs_le.mp (covers i)).1
  have y := radius_nn i
  have p := (top_nn i).trans f
  rw [widen,sqrt_le_iff]
  exact ⟨by positivity,by
    rw [rSq,eig_top]; nlinarith [radius_sq i,sq_sqrt p,mul_nonneg y (sqrt_nonneg (size X))]⟩

theorem l_limit (i : GroupState X) : √(lSq i) ≤ widen i := by
  have f := top_bound i
  have g := (abs_le.mp (covers i)).2
  have y := radius_nn i
  have p := (top_nn i).trans f
  rw [widen,sqrt_le_iff]
  exact ⟨by positivity,by
    rw [lSq,eig_top]; nlinarith [radius_sq i,sq_sqrt p,mul_nonneg y (sqrt_nonneg (size X))]⟩

variable [Nonempty X]

omit [Nonempty X] in
theorem length_sq (i : GroupState X) :
    (bloch i).1 ^ 2 + (bloch i).2 ^ 2 = (topZ i / size X)^2 := by
  simp only [bloch,div_pow,← add_div,radius_sq]
  ring

theorem length_eq (i : GroupState X) : Cell.len (bloch i) = topZ i / size X := by
  rw [Cell.len,length_sq,sqrt_sq (div_nonneg (top_nn _) (size_pos _).le)]

theorem in_disk (i : GroupState X) : Cell.Valid (bloch i) := by
  refine ⟨div_nonneg (radius_nn _) (size_pos _).le,?_⟩
  rw [length_sq]
  exact pow_le_one₀ (div_nonneg (top_nn _) (size_pos _).le)
    ((div_le_one (size_pos X)).mpr (top_bound _))

theorem loss_mul (X : Type) [Fintype X] [Nonempty X] :
    size X ^ 2 * loss X = 4 * size X * √(size X) + 4 * size X := by
  have p := size_pos X
  unfold loss
  field_simp
  nlinarith [sq_sqrt p.le]

theorem gram_limit (i j : GroupState X) :
    2 * (√(rSq i * lSq j) + √(lSq i * rSq j)) ≤
    radius i * radius j + size X ^ 2 * loss X := by
  rw [sqrt_mul (r_nonneg _),sqrt_mul (l_nonneg _),loss_mul]
  have u := mul_le_mul (r_limit i) (l_limit j) (sqrt_nonneg _)
    ((sqrt_nonneg _).trans (r_limit _))
  have v := mul_le_mul (l_limit i) (r_limit j) (sqrt_nonneg _)
    ((sqrt_nonneg _).trans (l_limit _))
  apply (mul_le_mul_of_nonneg_left (add_le_add u v) (by norm_num : (0:ℝ) ≤ 2)).trans
  unfold widen
  nlinarith [sq_sqrt (size_pos X).le,mul_le_mul_of_nonneg_right (radius_le i)
    (sqrt_nonneg (size X)),mul_le_mul_of_nonneg_right (radius_le j) (sqrt_nonneg (size X))]

end Macro
end HH
