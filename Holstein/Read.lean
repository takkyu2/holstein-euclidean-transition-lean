module

public import Holstein.SlopeZ

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Heat Set

variable {β : ℝ} (d m : ℕ) [NeZero m] (t : ℝ)

theorem fixed_slope {x y : ℝ} (hb : 1 ≤ β) (h : x ≠ y) :
    Tendsto (slope (bulk d m t β) x) (𝓝 y) (𝓝 (slope (bulk d m t β) x y)) := by
  simp only [funext (fun z => slope_def_field (bulk d m t β) x z)]
  exact (((lip d m hb t).continuous.tendsto y).sub_const _).div
    (tendsto_id.sub_const _) (sub_ne_zero.mpr h.symm)

theorem left_read (hb : 1 ≤ β) {x r : ℝ}
    (s : HasDerivWithinAt (bulk d m t β) r (Iio x) x)
    {a b : ℝ} (ha : a < r) (hb' : r < b) :
    ∀ᶠ y in 𝓝[<] x, ∀ᶠ n in atTop,
      a < rho d m t β y n ∧ rho d m t β y n < b := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp s
  obtain ⟨z,hz,q⟩ := (eventually_mem_nhdsWithin.and (h.eventually_const_lt ha)).exists
  change z < x at hz
  rw [slope_comm] at q
  have p := ((fixed_slope d m t hb hz.ne).mono_left
    (nhdsWithin_le_nhds (s:=Iio x))).eventually_const_lt q
  have f : ∀ᶠ y in 𝓝[<] x, z < y :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_const_lt hz
  filter_upwards [eventually_mem_nhdsWithin,h.eventually_lt_const hb',p,f] with y g k u l
  rw [slope_comm] at k
  exact (lower_read d m t hb l u).and (upper_read d m t hb g k)

theorem right_read (hb : 1 ≤ β) {x r : ℝ}
    (s : HasDerivWithinAt (bulk d m t β) r (Ioi x) x)
    {a b : ℝ} (ha : a < r) (hb' : r < b) :
    ∀ᶠ y in 𝓝[>] x, ∀ᶠ n in atTop,
      a < rho d m t β y n ∧ rho d m t β y n < b := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp s
  obtain ⟨z,hz,q⟩ := (eventually_mem_nhdsWithin.and (h.eventually_lt_const hb')).exists
  change x < z at hz
  rw [slope_comm] at q
  have p := ((fixed_slope d m t hb hz.ne').mono_left
    (nhdsWithin_le_nhds (s:=Ioi x))).eventually_lt_const q
  have f : ∀ᶠ y in 𝓝[>] x, y < z :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const hz
  filter_upwards [eventually_mem_nhdsWithin,h.eventually_const_lt ha,p,f] with y g k u l
  rw [slope_comm] at u
  exact (lower_read d m t hb g k).and (upper_read d m t hb l u)

theorem at_smooth (hb : 1 ≤ β) {x r : ℝ} (s : HasDerivAt (bulk d m t β) r x) :
    Tendsto (rho d m t β x) atTop (𝓝 r) := by
  have a := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp s.hasDerivWithinAt
  have b := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp s.hasDerivWithinAt
  refine tendsto_order.mpr ⟨fun y q => ?_,fun y q => ?_⟩
  · obtain ⟨z,hz,e⟩ := (eventually_mem_nhdsWithin.and (a.eventually_const_lt q)).exists
    rw [slope_comm] at e
    exact lower_read d m t hb hz e
  · obtain ⟨z,hz,e⟩ := (eventually_mem_nhdsWithin.and (b.eventually_lt_const q)).exists
    exact upper_read d m t hb hz e

theorem side_derivatives (hb : 1 ≤ β) (x : ℝ) :
    ∃ a b, HasDerivWithinAt (bulk d m t β) a (Iio x) x ∧
      HasDerivWithinAt (bulk d m t β) b (Ioi x) x ∧ a ≤ b := by
  have g := convex d m hb t
  have p : x ∈ interior (Set.univ : Set ℝ) := by simp
  exact ⟨_,_,g.hasDerivWithinAt_leftDeriv_of_mem_interior p,
    g.hasDerivWithinAt_rightDeriv_of_mem_interior p,g.leftDeriv_le_rightDeriv_of_mem_interior p⟩

end Z8
end HH
