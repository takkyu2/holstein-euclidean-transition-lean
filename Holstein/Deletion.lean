module

public import Holstein.Clusters

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas

open Wall

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : Net V) {A B C D : Finset V} {i j : V}
open scoped Classical

namespace Net

def dilute : ℝ := 1/1000000000000
def decay : ℝ := 1/10000000

structure Light (w : Finset V → ℝ) : Prop where
  vac : w ∅ = 1
  factor : ∀ A B, G.apart A B → w (A ∪ B) = w A * w B
  small : ∀ A, |w A| ≤ dilute^A.card

def partition (w : Finset V → ℝ) (A : Finset V) := ∑ C ∈ A.powerset, w C
def ratio (w : Finset V → ℝ) (i : V) (A : Finset V) :=
  partition w A / partition w (A.erase i)

def price (w : Finset V → ℝ) (i : V) (A : Finset V) := log (ratio w i A)
variable {w w' : Finset V → ℝ}

theorem recurrence (h : G.Light w) (A : Finset V) (i : V) :
    partition w A = partition w (A.erase i) +
      ∑ C ∈ G.clan i A, w C * partition w (A \ G.halo C) := by
  have r := G.sum_parts i A w
  have q : (A.powerset.filter fun t => i ∉ t) = (A.erase i).powerset := by
    ext z
    rw [mem_filter,mem_powerset,mem_powerset]
    constructor
    · exact fun e x k => mem_erase.mpr ⟨fun b => e.2 (b ▸ k),e.1 k⟩
    · exact fun e => ⟨fun _ k => (mem_erase.mp (e k)).2,fun j => (mem_erase.mp (e j)).1 rfl⟩
  unfold partition
  rw [← sum_filter_add_sum_filter_not A.powerset (i ∈ ·) w,← r,q,add_comm]
  congr 1
  rw [choices,sum_sigma]
  refine sum_congr rfl fun C z => ?_
  rw [mul_sum]
  exact sum_congr rfl fun B b =>
    h.factor C B (G.selected (t:=⟨C,B⟩) (mem_sigma.mpr ⟨z,b⟩)).2.1

theorem partial_subset (g : C ∈ G.clan i A) :
    A \ G.halo C ⊆ A.erase i := by
  obtain ⟨p,-⟩ := G.mem_clan.mp g
  intro j v
  obtain ⟨h,k⟩ := mem_sdiff.mp v
  exact mem_erase.mpr ⟨fun e => k (e ▸ G.extend _ p),h⟩

omit [Fintype V] in
theorem diff_subset (C A : Finset V) (i : V) :
    A.erase i \ (A \ G.halo C) ⊆ G.halo C := by
  intro j t
  obtain ⟨h,k⟩ := mem_sdiff.mp t
  exact not_not.mp fun v => k (mem_sdiff.mpr ⟨(mem_erase.mp h).2,v⟩)

end Net

end Gas
end HH
