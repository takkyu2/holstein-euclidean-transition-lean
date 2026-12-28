module

public import Holstein.WaveStack

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}

def cut (I : Submodule ℝ E) (v : E) := v - I.starProjection v

theorem cut_orth (I : Submodule ℝ E) (v : E) : cut I v ∈ Iᗮ :=
  Submodule.sub_starProjection_mem_orthogonal v

theorem cut_dif (I : Submodule ℝ E) (v : E) : v-cut I v ∈ I := by
  rw [cut,sub_sub_cancel]
  exact (I.orthogonalProjectionOnto v).property

theorem cut_ne (h : v ∉ I) : cut I v ≠ 0 :=
  sub_ne_zero.mpr fun e => h (Submodule.starProjection_eq_self_iff.mp e.symm)

theorem cut_min (I : Submodule ℝ E) (v : E) {w : E} (h : w ∈ I) :
    ‖cut I v‖ ≤ ‖v+w‖ := by
  rw [cut,Submodule.starProjection_minimal]
  have r : BddBelow (Set.range (fun x : I => ‖v-(x:E)‖)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,rfl⟩
    exact norm_nonneg _
  simpa using ciInf_le r (⟨-w,I.neg_mem h⟩ : I)

theorem cut_smul (I : Submodule ℝ E) (t : ℝ) (v : E) :
    cut I (t • v) = t • cut I v := by rw [cut,map_smul,cut,smul_sub]

end Wave
end HH
