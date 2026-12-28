module

public import Holstein.PlaneRows

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Word Matrix Heat Flow

variable {d m L K R : ℕ} [NeZero m] [NeZero L] {β t μ u : ℝ}


def BareMatrix (m L : ℕ) [NeZero m] [NeZero L] (t β μ : ℝ) (M : Op (Site (Index 2 m L))) :=
  ∀ R : ∀ k, Op (Basis (Index 2 m L) k), (∀ k, Frame (wire 2 m L) t (R k)) →
    ∀ x y, Tendsto (fun k => hotCorrelation (wire 2 m L) t β μ (R k) true x y)
      atTop (𝓝 (M x y))

def PlanarBound (m L : ℕ) [NeZero m] [NeZero L] (t β μ : ℝ) (u : ℝ) :=
  ∃ M : Op (Site (Index 2 m L)), BareMatrix m L t β μ M ∧
    (∀ i j, |M i j| ≤ envelope2 u (sep j.2.1 i.2.1)) ∧
    (∀ v, 0 ≤ ev v M ∧ ev v M ≤ 32 * envelope2 u L * vol (Index 2 m L) * mass v) ∧
    (∀ i j : Box 2 L, |pairing m t β μ i j| ≤ envelope2 u (sep j i))

theorem plane_bound (m : ℕ) [NeZero m] (h : 3 ≤ L) (b : 1 ≤ β) (a : 0 ≤ t) (μ : ℝ) :
    PlanarBound m L t β μ (exponent2 m β t) := by
  have g := thermal_validity _ _ _ t β μ (budget 2 m h) b
  obtain ⟨_,_,_,_,_,_,_,l⟩ := g.2
  obtain ⟨M,c,r⟩ := l true
  choose U f using fun K => exists_frame K (wire 2 m L) t
  have q := zero_le_one.trans b
  have z : ∀ i j, |M i j| ≤ envelope2 (exponent2 m β t) (sep j.2.1 i.2.1) := by
    intro i j
    exact le_of_tendsto (r U f i j).abs
      (Eventually.of_forall fun K => pair_site_bound h q a μ (f K) i j)
  refine ⟨M,r,z,fun v => ⟨c.2.2.1 v,
    next_ev ((exponent_bounds _ q a).2.1.trans (by norm_num)) c.1 z v⟩,?_⟩
  intro i j
  refine le_of_tendsto (pairing_limit h b i j).abs (Eventually.of_forall fun K => ?_)
  rw [pair_by_sites i j (f K)]
  exact avg_bdd fun x => avg_bdd fun y => pair_site_bound h q a μ (f K) (leg i x) (leg j y)

end Z8
end HH
