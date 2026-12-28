module

public import Holstein.PairNorm

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Z8

open Word Matrix Heat Flow
variable {d m L K : ℕ} [NeZero m] [NeZero L] {β t μ c k u : ℝ}
    {M : Op (Site (Index d m L))}

def ResolvesPair (d m L : ℕ) [NeZero m] [NeZero L] (t β μ : ℝ)
    (M : Op (Site (Index d m L))) :=
  ∀ R : ∀ q, Op (Basis (Index d m L) q), (∀ q, Frame (wire d m L) t (R q)) →
    ∀ x y, Tendsto (fun q => hotCorrelation (wire d m L) t β μ (R q) true x y)
      atTop (𝓝 (M x y))

theorem cell_value (h : 3 ≤ L) (b : 1 ≤ β) (a : ResolvesPair d m L t β μ M)
    (i j : Box d L) : pairing m t β μ i j = uniformCell m M i j := by
  choose U f using fun K => exists_frame K (wire d m L) t
  refine tendsto_nhds_unique (pairing_limit h b i j) ?_
  simp_rw [show paired m t β μ i j = (fun k =>
    uniformCell m (hotCorrelation (wire d m L) t β μ (U k) true) i j) from
      funext fun k => pair_by_sites i j (f k) β μ]
  exact (tendsto_finsetSum univ fun x _ => (tendsto_finsetSum univ fun y _ =>
    a U f (leg i x) (leg j y)).div_const _).div_const _

theorem cell_diag (h : 3 ≤ L) (b : 1 ≤ β) (i : Box d L) :
    0 ≤ pairing m t β μ i i := by
  refine ge_of_tendsto (pairing_limit h b i i) (Eventually.of_forall fun K => ?_)
  obtain ⟨U,z⟩ := exists_frame K (wire d m L) t
  rw [paired_hot i i z]
  exact sum_nonneg fun x _ => mul_nonneg (prob_pos ..).le
    (sum_nonneg fun y _ => mul_self_nonneg _)

end Z8
end HH
