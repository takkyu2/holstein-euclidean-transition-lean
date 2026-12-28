module

public import Holstein.RadiusZ

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X]


def cap (i : Double X) := radius i.1 * radius i.2 + size X ^ 2 * loss X
def cost (i : Double X) := chargeCost i.1 + chargeCost i.2
def free (c h : ℝ) (i : Double X) := Cell.freeCell Δ c h (bloch i.1) (bloch i.2)

def slack (y : Vec (Double X)) :=
  ((∑ i, cap i * y i ^ 2) - 4 * ev y (bridge X)) / size X ^ 2

def defect (c h f : ℝ) (y : Vec (Double X)) :=
  slack y + ∑ i, (free c h i - f) * y i ^ 2

def spinBeta (X : Type) [Fintype X] (c : ℝ) := c / (size X * J)

variable [Nonempty X]

theorem slack_nn (y : Vec (Double X)) : 0 ≤ slack y := by
  have u := spectral_cs (bridge_gram X) (bridge_gram_T X) y
  refine div_nonneg (sub_nonneg.mpr ?_) (sq_nonneg _)
  rw [show (4:ℝ) * ev y (bridge X) = 2 * (2 * ev y (bridge X)) by ring]
  apply (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (gram_limit _ _) (sq_nonneg _)

theorem defect_nn {c h f : ℝ} (hmin : ∀ A B, Cell.Valid A → Cell.Valid B →
    f ≤ Cell.freeCell Δ c h A B) (y : Vec (Double X)) : 0 ≤ defect c h f y :=
  add_nonneg (slack_nn _) (sum_nonneg fun _ _ =>
    mul_nonneg (sub_nonneg.mpr (hmin _ _ (in_disk _) (in_disk _))) (sq_nonneg _))

theorem local_identity (i : Double X) {c : ℝ} (hc : 0 < c) (h : ℝ) :
    spinBeta X c * energyZ h i - cost i = c * size X *
      (free c h i - Δ - loss X + cap i / size X ^ 2) := by
  rw [spinBeta,energyZ,cost,chargeCost,chargeCost,free,Cell.freeCell,length_eq,length_eq,cap]
  simp only [bloch]
  have := J_pos
  have := size_pos X
  field_simp
  ring

theorem energy_identity (x : Vec (Double X)) (hx : mass x = 1)
    {c : ℝ} (hc : 0 < c) (h f : ℝ) :
    let y := basis X *ᵥ x
    spinBeta X c * ev x (pulled X h) - ev y (diagonal cost) =
      c * size X * (f - Δ - loss X + defect c h f y) := by
  let y := basis X *ᵥ x
  have a : ∑ i, (y i)^2 = 1 := ((basis_ortho X).parseval x).trans hx
  have g := calc
    spinBeta X c * (∑ i, energyZ h i * y i ^ 2) - ∑ i, cost i * y i ^ 2 =
        ∑ i, (spinBeta X c * energyZ h i - cost i) * y i ^ 2 := by
      simp only [Finset.mul_sum,sub_mul,mul_assoc,sum_sub_distrib]
    _ = c * size X * (∑ i, (free c h i - Δ - loss X + cap i / size X ^ 2) * y i ^ 2) := by
      simp only [local_identity _ hc h,Finset.mul_sum,mul_assoc]
  have z : spinBeta X c * J = c * size X / size X ^ 2 := by
    unfold spinBeta
    have := size_pos X
    have := J_pos
    field_simp
  have q : ∑ i, cap i / size X ^ 2 * y i ^ 2 =
      (∑ i, cap i * y i ^ 2) / size X ^ 2 := by
    simp only [div_mul_eq_mul_div,Finset.sum_div]
  dsimp only
  rw [ev_exact,ev_diag,mul_sub,sub_right_comm,g]
  change _ - spinBeta X c * (4 * J * ev y (bridge X)) =
    c * size X * (f - Δ - loss X + defect c h f y)
  rw [show spinBeta X c * (4 * J * ev y (bridge X)) =
    (spinBeta X c * J) * (4 * ev y (bridge X)) by ring,z]
  simp only [defect,slack,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,q,← Finset.mul_sum,a]
  ring

end Macro
end HH
