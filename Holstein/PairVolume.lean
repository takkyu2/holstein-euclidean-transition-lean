module

public import Holstein.PairSignal

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Z8

open Word Matrix Heat Flow
variable {m : ℕ} [NeZero m] {c t k : ℝ}

def BulkStatic (m : ℕ) [NeZero m] (t β μ : ℝ) :=
  ∀ᶠ n in atTop, let L := phaseIndex n+3
    β * vol (Index 3 m L) * baseline ≤ Kubo.susceptibility (wire 3 m L) t β μ

theorem bulk_static (b : 2 ≤ beta c m t) (z : Keel.LongPair m c t k) :
    BulkStatic m t (beta c m t) (field m t k) := by
  have r := rising_three b z
  have w := zero_lt_one.trans_le (show 1 ≤ beta c m t by linarith only [b])
  have p := r.2.2.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))
  filter_upwards [z,p] with n h q
  let L := phaseIndex n+3
  let S := pairWeight 3 m L t (beta c m t) (field m t k)
  have l := (phase_shape n).1
  have a : vol (Index 3 m L) * (Keel.pairFloor/2) ≤ S :=
    mul_le_mul_of_nonneg_left (aggregate _ (count_cells l (by decide)) Keel.pairFloor_pos.le
      (fun i => cell_diag l (by linarith only [b]) i) h) (vol_pos _).le
  have v := (mul_pos (vol_pos _) (half_pos Keel.pairFloor_pos)).trans_le a
  refine le_trans ?_ ((lt_div_iff₀ (mul_pos w v)).mp q).le
  have eq : baseline = (1/2)*(Keel.pairFloor/2) := by
    unfold baseline Keel.pairFloor
    ring
  rw [eq]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left a w.le) (by norm_num : (0:ℝ) ≤ 1/2))

end Z8
end HH
