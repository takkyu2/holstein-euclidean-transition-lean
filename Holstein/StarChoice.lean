module

public import Holstein.FoldBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Fold

open Word Matrix

open Gas
variable {V : Type} [DecidableEq V] (G : Net V)

def Spaced (S : Finset V) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (G.stars i) (G.stars j)

theorem packing (C : Finset V) :
    ∃ S ⊆ C, Spaced G S ∧ C.card ≤ 49*S.card := by
  classical
  let family := C.powerset.filter (Spaced G)
  have ne : family.Nonempty := ⟨∅,by simp [family,Spaced]⟩
  obtain ⟨S,t,u⟩ := exists_max_image family card ne
  obtain ⟨s,h⟩ := mem_filter.mp t
  have f := mem_powerset.mp s
  refine ⟨S,f,h,?_⟩
  have a : C ⊆ G.halo (G.halo S) := by
    intro i k
    by_contra w
    have d (j) (g : j ∈ S) : Disjoint (G.stars i) (G.stars j) := by
      exact disjoint_left.mpr fun z x y =>
        w (G.halo_mem.mpr ⟨z,G.halo_mem.mpr ⟨j,g,y⟩,G.sym x⟩)
    have l : Spaced G (insert i S) := by
      intro a ha b hb e
      rcases mem_insert.mp ha with rfl|p <;> rcases mem_insert.mp hb with rfl|q
      · exact (e rfl).elim
      · exact d _ q
      · exact (d _ p).symm
      · exact h _ p _ q e
    have r := u (insert i S) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset k f),l⟩)
    have j : i ∉ S := fun p => w (G.extend _ (G.extend _ p))
    rw [card_insert_of_notMem j] at r
    omega
  exact (card_le_card a).trans (by have := G.halo_size S;have := G.halo_size (G.halo S); omega)

theorem select (side : V → Bool) (C : Finset V) :
    ∃ b, ∃ S ⊆ C, Spaced G S ∧ (∀ i ∈ S, side i = b) ∧ C.card ≤ 98*S.card := by
  obtain ⟨S,g,h,u⟩ := packing G C
  let F := fun b : Bool => S.filter (fun i => side i = b)
  have s : S ⊆ F false ∪ F true := by
    intro i p
    cases r : side i <;> simp [F,r,p]
  have y := (card_le_card s).trans (card_union_le ..)
  obtain ⟨b,t⟩ : ∃ b, C.card ≤ 98*(F b).card := by
    by_cases k : (F true).card ≤ (F false).card
    · exact ⟨false,by omega⟩
    · exact ⟨true,by omega⟩
  have l : F b ⊆ S := filter_subset ..
  exact ⟨b,F b,l.trans g,fun _ p _ q => h _ (l p) _ (l q),
    fun i p => (mem_filter.mp p).2,t⟩

end Fold
end HH
