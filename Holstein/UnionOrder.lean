module

public import Holstein.UnionMass
public import Holstein.KeelOrder

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Z8

open Word Matrix Heat Flow
variable {d m L K : ℕ} [NeZero m] [NeZero L] {β t μ c k u : ℝ}
    {M : Op (Site (Index d m L))}

def Extensive (m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∀ᶠ n in atTop, let L := phaseIndex n+3
    ∃ ρ C S, ∃ M : Op (Site (Index 3 m L)),
      Gibbs (wire 3 m L) t (beta c m t) (field m t k) ρ C S ∧
      ResolvesPair 3 m L t (beta c m t) (field m t k) M ∧ OrderMatrix S M ∧
      Keel.pairFloor/2 ≤ S

theorem pair_census (l : 3 ≤ L) (b : 1 ≤ β) (t μ : ℝ) (d m : ℕ) [NeZero m] :
    ∃ ρ C S, ∃ M : Op (Site (Index d m L)), Gibbs (wire d m L) t β μ ρ C S ∧
      ResolvesPair d m L t β μ M ∧ OrderMatrix S M ∧
      S = avg fun i : Box d L => avg fun j : Box d L => pairing m t β μ i j := by
  obtain ⟨_,_,ρ,C,S,g,_,_,q⟩ := thermal_validity _ _ _ t β μ (budget d m l) b
  obtain ⟨M,h,z⟩ := q true
  refine ⟨ρ,C,S,M,g,z,h,?_⟩
  have e : OrderMatrix S M := h
  simp_rw [cell_value l b (M:=M) (t:=t) (μ:=μ) z,← mean_uniform]
  exact e.2.2.2.1.symm

theorem extensive (b : 1 ≤ beta c m t) (a : Keel.LongPair m c t k) : Extensive m c t k := by
  filter_upwards [a] with n q
  have h := (phase_shape n).1
  obtain ⟨ρ,C,S,M,g,r,o,e⟩ := pair_census h b t (field m t k) 3 m
  refine ⟨ρ,C,S,M,g,r,o,?_⟩
  rw [e]
  exact aggregate _ (count_cells h (by decide)) Keel.pairFloor_pos.le
    (fun i => cell_diag h b i) q

end Z8
end HH
