module

public import Holstein.PairThermal

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Z8

open Word Matrix Heat Flow
variable {d m L : ℕ} [NeZero m] [NeZero L] {t β μ c k : ℝ}

def RisingPair (d m : ℕ) [NeZero m] (t β μ : ℝ) :=
  let S := fun n => pairWeight d m (phaseIndex n+3) t β μ
  let χ := fun n => Kubo.susceptibility (wire d m (phaseIndex n+3)) t β μ
  Tendsto S atTop atTop ∧ Tendsto χ atTop atTop ∧
    Tendsto (fun n => χ n / (β * S n)) atTop (𝓝 1)

theorem rising_pair (b : 2 ≤ β)
    (w : Tendsto (fun n => pairWeight d m (phaseIndex n+3) t β μ) atTop atTop) :
    RisingPair d m t β μ := by
  let A := β * Kubo.toll (m + 2*(d:ℝ)) t μ β
  have v := w.const_mul_atTop (by linarith only [b] : 0 < β)
  have z (n : ℕ) := (trace_control d m t μ b _ (phase_shape n).1).2.2.2.2.2.2.2
  refine ⟨w,?_,asymptotic_ratio v z⟩
  apply tendsto_atTop_mono' atTop _ (tendsto_atTop_add_const_right _ (-A) v)
  exact Eventually.of_forall fun n => by
    dsimp only [A]
    linarith only [(abs_le.mp (z n)).1]

theorem rising_plane (b : 2 ≤ β) (z : Census m t β μ) : RisingPair 2 m t β μ :=
  ⟨z.1,(static_rise z b).1,(static_scale z b).1⟩

theorem vol_growth (a : 0 < d) (m : ℕ) [NeZero m] :
    Tendsto (fun n => vol (Index d m (phaseIndex n+3))) atTop atTop := by
  have p : Tendsto (fun n => (↑(phaseIndex n+3:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 3).comp phase_large)
  apply tendsto_atTop_mono' atTop _ p
  refine Eventually.of_forall fun n => ?_
  have l : (1:ℝ) ≤ (↑(phaseIndex n+3:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ phaseIndex n+3)
  have i : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  simp only [vol,Index,size,Fintype.card_prod,Box,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow]
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2))
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) i)
  simpa using pow_le_pow_right₀ l a

theorem rising_three (b : 2 ≤ beta c m t) (z : Keel.LongPair m c t k) :
    RisingPair 3 m t (beta c m t) (field m t k) := by
  apply rising_pair b
  apply tendsto_atTop_mono' atTop _ ((vol_growth (show 0 < 3 by decide) m).atTop_mul_const
    (half_pos Keel.pairFloor_pos))
  filter_upwards [z] with n h
  have l := (phase_shape n).1
  refine mul_le_mul_of_nonneg_left ?_ (vol_pos _).le
  exact aggregate _ (count_cells l (by decide)) Keel.pairFloor_pos.le
    (fun i => cell_diag l (by linarith only [b]) i) h

end Z8
end HH
