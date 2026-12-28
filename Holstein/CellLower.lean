module

public import Holstein.ProductTrial
public import Holstein.CellUpper

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X]


variable {A B : Cell.Spin} {U V : Op Bool}

theorem avg_add (M N : Op (Double X)) :
    avg A B U V (M+N) = avg A B U V M + avg A B U V N := by
  simp only [avg,ev_add,mul_add,sum_add_distrib]

theorem avg_sub (M N : Op (Double X)) :
    avg A B U V (M-N) = avg A B U V M - avg A B U V N := by
  simp only [avg,ev_sub,mul_sub,sum_sub_distrib]

theorem avg_scale (r : ℝ) (M : Op (Double X)) :
    avg A B U V (r • M) = r * avg A B U V M := by
  simp only [avg,ev_smul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem avg_trans (M : Op (Double X)) :
    avg A B U V Mᵀ = avg A B U V M := by simp only [avg,ev_T]

theorem avg_id (X : Type) [Fintype X] [DecidableEq X] (a : Represents A U)
    (b : Represents B V) : avg (X:=X) A B U V 1 = 1 := by
  rw [← ten_one,avg_tensor,avg_one a,avg_one b,one_mul]

theorem trial_cost (X : Type) [Fintype X] [DecidableEq X] (a : Represents A U)
    (b : Represents B V) (h : ℝ) :
    avg A B U V (pulled X h) = size X^2 * J *
    (Δ * A.1 * B.1 - A.2 * B.2 - h * (A.1 + B.1) - Δ) := by
  rw [energy,avg_sub,avg_add,avg_add,avg_scale,avg_scale,avg_scale,avg_scale,
    avg_add,avg_trans,netZ,avg_add,avg_id X a b,exchange]
  simp only [avg_tensor,avg_T,avg_z a,avg_z b,avg_up a,avg_up b,avg_one a,avg_one b]
  ring

theorem cell_lower (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    {c : ℝ} (hc : 0 < c) (h : ℝ) (v : Cell.Valid A) (w : Cell.Valid B) :
    c * size X * (Δ - Cell.freeCell Δ c h A B) ≤ pressure X c h := by
  obtain ⟨U,a⟩ := represents v
  obtain ⟨V,b⟩ := represents w
  have k := trial_lower (pulled_T X h) (ten_ortho (product_ortho X a.1)
    (product_ortho X b.1)) (spinBeta X c) (prior A B) (prior_nn v w) (prior_sum X A B)
  rw [prior_log] at k
  change -spinBeta X c * avg A B U V (pulled X h) - _ ≤ _ at k
  rw [trial_cost X a b] at k
  refine le_trans (le_of_eq ?_) k
  have := size_pos X
  have := J_pos
  rw [spinBeta,Cell.freeCell]
  field_simp
  ring

end Macro
end HH
