module

public import Holstein.PlaneColumn

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Z8

open Word Matrix Heat Flow
variable {m L K : ℕ} [NeZero m] [NeZero L] {β t μ c k u : ℝ}
    {M : Op (Site (Index 2 m L))}

def structure2 (m L : ℕ) [NeZero m] [NeZero L] (t β μ : ℝ) :=
  vol (Index 2 m L) * (avg fun x : Box 2 L => avg fun y : Box 2 L => pairing m t β μ x y)

def PowerLaw (m : ℕ) [NeZero m] (t β μ : ℝ) :=
  0 < exponent2 m β t ∧ 0 < baseline ∧
    ∀ᶠ n in atTop, ∀ x y : Box 2 (phaseIndex n+3), 10000 ≤ sep x y →
      baseline * Drum.depth (sep x y) ≤ pairing m t β μ x y ∧
        |pairing m t β μ x y| ≤ envelope2 (exponent2 m β t) (sep y x)

def Census (m : ℕ) [NeZero m] (t β μ : ℝ) :=
  Tendsto (fun n => structure2 m (phaseIndex n+3) t β μ) atTop atTop ∧
    ∀ᶠ n in atTop, let L := phaseIndex n+3
      ∃ ρ C S, ∃ M : Op (Site (Index 2 m L)),
        Gibbs (wire 2 m L) t β μ ρ C S ∧ ResolvesPair 2 m L t β μ M ∧ OrderMatrix S M ∧
        structure2 m L t β μ = vol (Index 2 m L) * S ∧ 2*m*column L ≤ vol (Index 2 m L) * S

theorem power_law (h : Drum.lowerPair m c t k) (g : 0 < t) (b : 1 ≤ beta c m t) :
    PowerLaw m t (beta c m t) (field m t k) := by
  refine ⟨(exponent_bounds m (zero_le_one.trans b) g.le).1,baseline_pos,?_⟩
  filter_upwards [h] with n y x z a
  obtain ⟨_,_,_,_,e⟩ := plane_bound m (phase_shape n).1 b g.le (field m t k)
  refine ⟨le_trans ?_ (y x z a),e x z⟩
  unfold baseline
  exact le_of_eq (by ring)

theorem census (h : Drum.lowerPair m c t k) (b : 1 ≤ beta c m t) :
    Census m t (beta c m t) (field m t k) := by
  constructor
  · have p : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have z : Tendsto (fun n => 2*(m:ℝ) * column (phaseIndex n+3)) atTop atTop :=
      (column_growth.comp ((tendsto_add_atTop_nat 3).comp phase_large)).const_mul_atTop
        (by positivity)
    apply tendsto_atTop_mono' atTop _ z
    filter_upwards [h] with n w
    exact columns (phase_shape n).1 b w
  filter_upwards [h] with n w
  obtain ⟨ρ,C,S,M,g,r,o,e⟩ := pair_census (phase_shape n).1 b t (field m t k) 2 m
  exact ⟨ρ,C,S,M,g,r,o,by rw [e];rfl,by rw [e];exact columns (phase_shape n).1 b w⟩

end Z8
end HH
