module

public import Holstein.BloomCount

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Gas.Net

open Wall
variable {V : Type} [DecidableEq V] (G : Net V)
    {A B C D : Finset V} {i j : V} {w u t : Finset V → ℝ} {p r : ℝ}
open scoped Classical

def blend (w u : Finset V → ℝ) (A B : Finset V) :=
  ∑ C ∈ A.powerset, w C * partition u (B \ G.halo C)

theorem screened (u : Finset V → ℝ) (B C : Finset V) :
    partition u (B \ G.halo C) = ∑ D ∈ B.powerset, if G.apart C D then u D else 0 := by
  rw [partition,← sum_filter]
  have e : (B \ G.halo C).powerset = B.powerset.filter (G.apart C) := by
    ext;rw [mem_filter,mem_powerset,mem_powerset,G.avoid]
  rw [e]

theorem blend_swap (w u : Finset V → ℝ) (A B : Finset V) :
    G.blend w u A B = G.blend u w B A := by
  simp only [blend,G.screened,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => sum_congr rfl fun C _ => ?_
  simp only [show G.apart C D ↔ G.apart D C from ⟨G.reverse,G.reverse⟩,mul_comm (w C)]

theorem blend_zero (h : w ∅ = 1) (l : u ∅ = 1) : G.blend w u ∅ ∅ = 1 := by
  simp [blend,h,l,partition]

theorem remove_union (A B C : Finset V) : A \ G.halo (B ∪ C) = (A \ G.halo B) \ G.halo C := by
  rw [G.near_union]
  ext;simp [and_assoc]

end Gas.Net
end HH
