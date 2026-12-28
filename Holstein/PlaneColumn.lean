module

public import Holstein.DrumHigh
public import Holstein.UnionOrder
public import Holstein.PlanarUpper

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Z8

open Word Matrix Heat Flow
variable {m L K : ℕ} [NeZero m] [NeZero L] {β t μ c k u : ℝ}
    {M : Op (Site (Index 2 m L))}

def nearby := ∑ r ∈ range (9999+1), (↑(8*(r+1):ℕ):ℝ) * 2

def baseline := (exp (-2)/6)^2 / 8

def column (L : ℕ) := (L:ℝ)^2 * (baseline * Drum.depth L) - nearby

theorem baseline_pos : 0 < baseline := by unfold baseline;positivity

theorem baseline_le : baseline ≤ 1 := by
  have a : exp (-2) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  unfold baseline
  nlinarith only [a,exp_pos (-2)]

theorem local_cost (x : Box 2 L) :
    ∑ y, (if sep y x ≤ 9999 then (2:ℝ) else 0) ≤ nearby := by
  rw [ring_sum x 9999 (fun _ => 2)]
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (shell_count _ _)) (by norm_num)

theorem column_bound (i : 3 ≤ L) (b : 1 ≤ β)
    (h : ∀ x y : Box 2 L, 10000 ≤ sep x y →
      (exp (-2)/6)^2 * (Drum.depth (sep x y)/8) ≤ pairing m t β μ x y) (x : Box 2 L) :
    column L ≤ ∑ y, pairing m t β μ y x := by
  have z : size (Box 2 L) = (L:ℝ)^2 := by simp [size,Box]
  rw [column,← z,← sum_const_univ,sub_le_iff_le_add]
  refine le_trans ?_ (add_le_add_right (local_cost x) _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  split
  · have g : |pairing m t β μ y x| ≤ 1 :=
      le_of_tendsto (pairing_limit i b y x).abs
        (Eventually.of_forall fun K => paired_norm y x m t β μ K)
    have e := mul_le_mul baseline_le (Drum.depth_small L) (Drum.depth_pos L).le zero_le_one
    linarith only [(abs_le.mp g).1,e]
  next a =>
    rw [add_zero]
    refine le_trans ?_ (h y x (by omega))
    unfold baseline
    linarith only [mul_le_mul_of_nonneg_left (Drum.depth_mono (sep_bound y x))
      (sq_nonneg (exp (-2)/6))]

theorem area_sum (f : Box 2 L → Box 2 L → ℝ) :
    size (Box 2 L) * (avg fun x => avg fun y => f x y) =
      avg fun y => ∑ x, f x y := by
  rw [avg_sum_eq,avg_sum]

theorem columns (i : 3 ≤ L) (b : 1 ≤ β)
    (h : ∀ x y : Box 2 L, 10000 ≤ sep x y →
      (exp (-2)/6)^2 * (Drum.depth (sep x y)/8) ≤ pairing m t β μ x y) :
    2*m*column L ≤ vol (Index 2 m L) * (avg fun x : Box 2 L =>
      avg fun y : Box 2 L => pairing m t β μ x y) := by
  have e : vol (Index 2 m L) = 2*m*size (Box 2 L) := by
    simp only [vol,Index,size,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    ring
  rw [e,mul_assoc (2*(m:ℝ)),area_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (avg_const (I:=Box 2 L) _).symm.trans_le (avg_le (column_bound i b h))

theorem column_growth : Tendsto column atTop atTop := by
  have z : Tendsto (fun n : ℕ => (n:ℝ) * (baseline/2) - nearby) atTop atTop :=
    by
      simp only [sub_eq_add_neg]
      exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const
        (div_pos baseline_pos (by norm_num)))
  apply tendsto_atTop_mono' atTop _ z
  filter_upwards [eventually_ge_atTop 1] with L h
  have l : (1:ℝ) ≤ L := by exact_mod_cast h
  have i : (L:ℝ)/2 ≤ (L:ℝ)^2 * Drum.depth L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Drum.depth_big L) (sq_nonneg _))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [l]
  unfold column
  linarith only [mul_le_mul_of_nonneg_left i baseline_pos.le]

end Z8
end HH
