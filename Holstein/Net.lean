module

public import Holstein.Extraction

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas

open Wall


structure Net (V : Type) where
  stars : V → Finset V
  center : ∀ i, i ∈ stars i
  sym : ∀ {i j}, j ∈ stars i → i ∈ stars j
  degree : ∀ i, (stars i).card ≤ 7

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : Net V) {A B C D : Finset V} {i j : V}
open scoped Classical

namespace Net

def halo (A : Finset V) := A.biUnion G.stars
def border (D : Finset V) := D.filter fun i => ¬ G.stars i ⊆ D
def apart (A B : Finset V) := Disjoint (G.halo A) B
def linked (A : Finset V) := Grows G.stars A
def family (i : V) := univ.filter fun C : Finset V => i ∈ C ∧ G.linked C
def clan (i : V) (A : Finset V) := (G.family i).filter (· ⊆ A)

omit [Fintype V] in
theorem halo_mem : j ∈ G.halo A ↔ ∃ i ∈ A, j ∈ G.stars i := mem_biUnion

omit [Fintype V] in
theorem halo_size (A : Finset V) : (G.halo A).card ≤ 7*A.card := by
  refine card_biUnion_le.trans ((sum_le_sum fun _ _ => G.degree _).trans_eq ?_)
  rw [sum_const,smul_eq_mul,mul_comm]

omit [Fintype V] in
theorem extend (A : Finset V) : A ⊆ G.halo A :=
  fun _ h => G.halo_mem.mpr ⟨_,h,G.center _⟩

omit [Fintype V] in
theorem crossing (u : G.linked C) (a : i ∈ C) (l : i ∈ D) (g : ¬ G.halo C ⊆ D) :
    ∃ j ∈ G.halo C, j ∈ G.border D := by
  by_cases h : C ⊆ D
  · obtain ⟨v,b,t⟩ := not_subset.mp g
    obtain ⟨j,w,z⟩ := G.halo_mem.mp b
    exact ⟨_,G.extend _ w,mem_filter.mpr ⟨h w,fun e => t (e z)⟩⟩
  have k : C ∩ D ≠ C := fun e => h (e ▸ inter_subset_right)
  obtain ⟨j,p,v,t,w,m,-⟩ := u _ inter_subset_left ⟨i,mem_inter.mpr ⟨a,l⟩⟩ k
  obtain ⟨b,f⟩ := mem_inter.mp p
  exact ⟨_,G.extend _ b,mem_filter.mpr ⟨f,fun e => w (mem_inter.mpr ⟨t,e m⟩)⟩⟩

theorem mem_family : A ∈ G.family i ↔ i ∈ A ∧ G.linked A := by simp [family]
theorem mem_clan : A ∈ G.clan i D ↔ i ∈ A ∧ G.linked A ∧ A ⊆ D := by
  simp [clan,mem_family,and_assoc]

end Net

end Gas
end HH
