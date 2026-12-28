module

public import Holstein.BloomBlend

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Gas.Net

open Wall
variable {V : Type} [DecidableEq V] (G : Net V)
    {A B C D : Finset V} {i j : V} {w u t : Finset V → ℝ} {p r : ℝ}
open scoped Classical
variable [Fintype V]

theorem blend_step (h : G.Light w) (u : Finset V → ℝ) (A B : Finset V) (i : V) :
    G.blend w u A B = G.blend w u (A.erase i) B + ∑ C ∈ G.clan i A,
      w C * G.blend w u (A \ G.halo C) (B \ G.halo C) := by
  have q : (A.powerset.filter fun t => i ∉ t) = (A.erase i).powerset := by
    ext z
    rw [mem_filter,mem_powerset,mem_powerset]
    constructor
    · exact fun e x k => mem_erase.mpr ⟨fun b => e.2 (b ▸ k),e.1 k⟩
    · exact fun e => ⟨fun _ k => (mem_erase.mp (e k)).2,fun j => (mem_erase.mp (e j)).1 rfl⟩
  unfold blend
  rw [← sum_filter_add_sum_filter_not A.powerset (i ∈ ·),← G.sum_parts i,q,add_comm]
  congr 1
  rw [choices,sum_sigma]
  refine sum_congr rfl fun C z => ?_
  rw [mul_sum]
  refine sum_congr rfl fun D b => ?_
  have m := (G.selected (t:=⟨C,D⟩) (mem_sigma.mpr ⟨z,b⟩)).2.1
  simp only [joined,h.factor C D m,G.remove_union,mul_assoc]

theorem after_erase (h : C ∈ G.clan i A) : A.erase i \ G.halo C = A \ G.halo C := by
  ext j
  rw [Finset.mem_sdiff,Finset.mem_sdiff]
  exact ⟨fun t => ⟨(mem_erase.mp t.1).2,t.2⟩,
    fun t => ⟨G.partial_subset h (mem_sdiff.mpr t),t.2⟩⟩

end Gas.Net
end HH
