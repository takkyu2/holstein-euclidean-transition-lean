module

public import Holstein.PairProbe

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Word Matrix Heat Flow

variable {d m L K : ℕ} [NeZero m] [NeZero L] {β t μ : ℝ}

def leg (i : Box d L) (x : Site (Fin m)) : Site (Index d m L) := (x.1,i,x.2)

omit [NeZero L] [NeZero m] in
theorem each_leg (i j : Box d L) (v : Vec (Basis (Index d m L) K)) :
    (dropPair m K i *ᵥ v) ⬝ᵥ (dropPair m K j *ᵥ v) =
      (2*size (Fin m))⁻¹^2 * ∑ x : Site (Fin m), ∑ y : Site (Fin m),
        correlation true v (leg i x) (leg j y) := by
  simp only [dropPair,smul_mulVec,sum_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    sq,mul_assoc]
  congr 2
  rw [dotProduct_comm,dot_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [dotProduct_comm,dot_sum]
  rfl

theorem average_sum {I J : Type} [Fintype I] [Fintype J]
    (A U : Op I) (β : ℝ) (f : I → J → ℝ) :
    Heat.average A U β (fun i => ∑ j, f i j) =
      ∑ j, Heat.average A U β (fun i => f i j) := by
  simp only [Heat.average,Finset.mul_sum]
  exact sum_comm

theorem paired_sites (i j : Box d L) {U : Op (Basis (Index d m L) K)}
    (u : Frame (wire d m L) t U) (β μ : ℝ) :
    paired m t β μ i j K = (2*size (Fin m))⁻¹^2 *
      ∑ x : Site (Fin m), ∑ y : Site (Fin m),
        hotCorrelation (wire d m L) t β μ U true (leg i x) (leg j y) := by
  rw [paired_hot i j u]
  simp only [each_leg,hotCorrelation,of_apply,av_scale,average_sum]

theorem pairing_limit (h : 3 ≤ L) (b : 1 ≤ β) (i j : Box d L) :
    Tendsto (paired m t β μ i j) atTop (𝓝 (pairing m t β μ i j)) := by
  choose R f using fun k => exists_frame k (wire d m L) t
  choose z g using hot_limit (budget d m h) t μ b true
  apply tendsto_nhds_limUnder
  exact ⟨_,Tendsto.congr' (Eventually.of_forall (fun k => (paired_sites i j (f k) β μ).symm))
    ((tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
      g (leg i x) (leg j y) R f).const_mul _)⟩

end Z8
end HH
