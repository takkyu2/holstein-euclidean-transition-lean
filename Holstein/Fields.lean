module

public import Holstein.CellLower

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X]


def sample (c h : ℝ) (j : Double X) := ∑ i, occupation c h i * vec h i j ^ 2
def onGrid (c h : ℝ) (f : Vec (Double X)) := ∑ j, sample c h j * f j

theorem sample_nn (c h : ℝ) (j : Double X) : 0 ≤ sample c h j :=
  sum_nonneg fun _ _ => mul_nonneg (occ_pos ..).le (sq_nonneg _)

theorem sample_sum (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) :
    ∑ j : Double X, sample c h j = 1 := by
  unfold sample
  rw [sum_comm]
  have g (i : Double X) : ∑ j, vec h i j ^ 2 = 1 := vec_mass _ _
  simp only [← Finset.mul_sum,g,mul_one,occ_sum]

theorem grid_avg (c h : ℝ) (g : Vec (Double X)) :
    gibbs c h (fun y => ∑ i, g i * y i ^ 2) = onGrid c h g := by
  simp only [gibbs,onGrid,sample,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem defect_avg (X : Type) [Fintype X] [DecidableEq X] (c h k f : ℝ) :
    gibbs c h (defect (X:=X) c k f) = gibbs c h (slack (X:=X)) +
      onGrid (X:=X) c h (free c k) - f := by
  have q := grid_avg (X:=X) c h (fun i => free c k i - f)
  rw [show gibbs c h (defect (X:=X) c k f) = gibbs c h (slack (X:=X)) +
    gibbs (X:=X) c h (fun y => ∑ i, (free c k i - f) * y i ^ 2) by
    simp only [gibbs,defect,mul_add,sum_add_distrib],q]
  simp only [onGrid,mul_sub,sum_sub_distrib,← Finset.sum_mul,sample_sum,one_mul,add_sub_assoc]

theorem grid_mono {c h : ℝ} {f g : Vec (Double X)} (e : ∀ i, f i ≤ g i) :
    onGrid c h f ≤ onGrid c h g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (e i) (sample_nn ..)

theorem shift_cost {A B : Cell.Spin} (a : Cell.Valid A) (b : Cell.Valid B) (c h k : ℝ) :
    Cell.freeCell Δ c h A B ≤ Cell.freeCell Δ c k A B + 2 * |h-k| := by
  have g : |A.1+B.1| ≤ 2 := (abs_le.mpr
    ⟨by linarith [a.fst.1,b.fst.1],by linarith [a.fst.2,b.fst.2]⟩)
  have u := (le_abs_self ((A.1+B.1)*(k-h))).trans
    (by rw [abs_mul,abs_sub_comm k h]
        exact mul_le_mul_of_nonneg_right g (abs_nonneg _) :
        |(A.1+B.1)*(k-h)| ≤ 2 * |h-k|)
  unfold Cell.freeCell
  linarith

variable [Nonempty X]

theorem defect_shift (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (c h k f : ℝ) :
    gibbs c h (defect (X:=X) c k f) ≤ gibbs c h (defect (X:=X) c h f) + 2 * |h-k| := by
  have g (i : Double X) : free c k i ≤ free c h i + 2*|h-k| := by
    rw [abs_sub_comm]
    exact shift_cost (in_disk _) (in_disk _) _ _ _
  have q := grid_mono (c:=c) (h:=h) g
  simp only [onGrid,mul_add,sum_add_distrib,← Finset.sum_mul,sample_sum,one_mul] at q
  rw [defect_avg,defect_avg]
  unfold onGrid
  linarith

end Macro
end HH
