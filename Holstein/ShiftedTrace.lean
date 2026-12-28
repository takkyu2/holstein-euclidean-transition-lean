module

public import Holstein.ParityHeat

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat

def reduced {I : Type} (d : I → Bool) (E : I → ℝ) (i : I) :=
  E i - if d i then 1/8 else 0

def levels {I : Type} [Fintype I] (A U : Op I) (i : I) := ev (U i) A

variable {I : Type} [Fintype I]

theorem correction_bound {d : I → Bool} {E : I → ℝ}
    (a : ∀ i, d i → 3/8 ≤ E i) {β : ℝ} (hb : 0 ≤ β) :
    traceZ (reduced d E) β ≤ traceZ E β + exp (-β/16) * traceZ E (β/2) := by
  unfold traceZ
  rw [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold reduced
  split
  next h =>
    refine le_add_of_nonneg_of_le (exp_pos _).le ?_
    rw [← Real.exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (a i h) hb]
  next =>
    rw [sub_zero]
    exact le_add_of_nonneg_right (by positivity)

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {t μ D β : ℝ} {w : Edge X → ℝ} {U : Op (Basis X K)}

variable [Nonempty X]

theorem half_penalty (hw : Budget w D) (a : Frame w t U)
    (small : allowance X D t μ ≤ 1/48) (large : 256*vol X + 2 ≤ β) :
    exp (-β/16) * Z (ham K w t μ) U (β/2) ≤ Z (ham K w t μ) U β := by
  have g : 0 < vol X := vol_pos _
  have hb : 0 ≤ β := by linarith
  refine (mul_le_mul_of_nonneg_left (Z_bound hw a.1.1 t μ (by linarith : 1 ≤ β/2))
    (exp_pos _).le).trans (le_trans ?_ (bottom_Z (ham_sym ..) (a.eigen μ) β))
  rw [← Real.exp_add,exp_le_exp]
  have h := (abs_le.mp (bottom_range hw K t μ)).2
  linarith only [mul_le_mul_of_nonneg_left small hb,mul_le_mul_of_nonneg_left h hb,large]

theorem reduced_Z (hw : Budget w D) (a : Frame w t U)
    (small : allowance X D t μ ≤ 1/48) (large : 256*vol X + 2 ≤ β) :
    traceZ (reduced oddSector (levels (ham K w t μ) U)) β ≤ 2 * Z (ham K w t μ) U β := by
  have b := vol_pos X
  rw [two_mul]
  exact (correction_bound (fun i h => odd_gap hw a i h small) (by linarith : 0 ≤ β)).trans
    (add_le_add le_rfl (half_penalty hw a small large))

end Word
end HH
