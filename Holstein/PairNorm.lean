module

public import Holstein.PairLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Word Matrix Heat Flow

variable {d m L K : ℕ} [NeZero m] [NeZero L] {β t μ : ℝ}

def uniformCell (m : ℕ) (M : Op (Site (Index d m L))) (i j : Box d L) :=
  avg fun x : Site (Fin m) => avg fun y : Site (Fin m) => M (leg i x) (leg j y)

theorem pair_by_sites (i j : Box d L) {U : Op (Basis (Index d m L) K)}
    (u : Frame (wire d m L) t U) (β μ : ℝ) :
    paired m t β μ i j K =
      uniformCell m (hotCorrelation (wire d m L) t β μ U true) i j := by
  rw [paired_sites i j u]
  simp only [uniformCell,avg,size_sites,← Finset.sum_div]
  simp only [div_eq_mul_inv]
  ring

theorem paired_norm (i j : Box d L) (m : ℕ) [NeZero m] (t β μ : ℝ) (K : ℕ) :
    |paired m t β μ i j K| ≤ 1 := by
  obtain ⟨U,q⟩ := exists_frame K (wire d m L) t
  rw [pair_by_sites i j q]
  exact avg_bdd fun x => avg_bdd fun y => (hot_valid q β μ true).2.1 _ _

end Z8
end HH
