module

public import Holstein.ShardMixed

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Relay Sew Shard

theorem precision (D : Book ρ₀) (h : 1000000 ≤ D.c) :
    ∀ᶠ m in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ K in atTop,
      ∃ ε, Precise ⟨D,m,K,t⟩ ε := by
  let δ := Fold.accuracy (background D) (Fold.margin D.c)
  have p : 0 < δ := Fold.accuracy_pos (bg_ge D) (Fold.margin_pos h)
  let ε := min ((1/2)/limit D) (δ / Board.charge D)
  have e : 0 < ε := lt_min (div_pos (by norm_num) (limit_pos D)) (div_pos p (Board.charge_pos D))
  have f : ε * limit D ≤ 1/2 := (le_div_iff₀ (limit_pos _)).mp (min_le_left ..)
  have g : ε * Board.charge D ≤ δ := (le_div_iff₀ (Board.charge_pos _)).mp (min_le_right ..)
  filter_upwards [Sew.universal 20000 D (radius_pos D).le e] with m y
  filter_upwards [y.curry] with t i
  filter_upwards [i] with K v
  exact ⟨ε,⟨e,f,v⟩,g⟩

theorem center_large (D : Junction) : ∀ᶠ m in atTop, 1 ≤ D.h m := by
  have x : (7:ℝ) ≤ Δ := Cell.delta_mem.1
  have b : (1:ℝ) < √(Δ^2-1) :=
    (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  exact (D.center.1.eventually_const_lt (b.trans D.meet.shift.1)).mono fun _ s => s.le

theorem cold (m : ℕ) [NeZero m] {c : ℝ} (a : 0 < c) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ 1 ≤ beta c m t := by
  have h : ContinuousAt (scale m) 0 := by unfold scale;fun_prop
  have y := (h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))).eventually_lt_const
    (show scale m 0 < c by simpa [scale] using a)
  filter_upwards [self_mem_nhdsWithin,y] with t i j
  exact ⟨i,(le_div_iff₀ (scale_pos m i)).mpr (by simpa using j.le)⟩

end Z8
end HH
