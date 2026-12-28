module

public import Holstein.SeamBand

@[expose] public section
noncomputable section

open Finset
namespace HH
namespace Seam

open Z8 Gas

variable {d L : ℕ} [NeZero L]

open scoped Classical

/-- Keep two cuts clear of every endpoint of a prescribed pair of edges. -/
theorem avoid (e : 600 ≤ L) (U : Finset (Z8.Box d L)) (h : U.card ≤ 4) :
    ∃ s t : Fin 6, s ≠ t ∧ (∀ x ∈ U, safe s x) ∧ (∀ x ∈ U, safe t x) := by
  let B := fun x : Z8.Box d L => univ.filter (fun s => ¬safe s x)
  let A := U.biUnion B
  have k (x) : (B x).card ≤ 1 := by
    apply card_le_one.mpr
    exact fun _ u _ w => unique e (mem_filter.mp u).2 (mem_filter.mp w).2
  have r : A.card ≤ 4 := calc
    _ ≤ ∑ x ∈ U, (B x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ U, 1 := sum_le_sum fun i _ => k i
    _ ≤ _ := by simpa using h
  have w (s : Fin 6) (f : s ∈ univ \ A) (x) (y : x ∈ U) : safe s x := by
    by_contra g
    exact (mem_sdiff.mp f).2 (mem_biUnion.mpr ⟨x,y,mem_filter.mpr ⟨mem_univ _,g⟩⟩)
  have u : 1 < (univ \ A).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨s,a,t,b,j⟩ := one_lt_card.mp u
  exact ⟨s,t,j,w s a,w t b⟩

structure Pick (v : d ≤ 3) (s : Fin 6) (b : Bool) (R : Finset (Z8.Box d L)) : Prop where
  spaced : Fold.Spaced (grid v L) R
  color : ∀ i ∈ R, shade s i = b
  clear : ∀ i ∈ R, safe s i

theorem pick (v : d ≤ 3) (e : 600 ≤ L) (C U : Finset (Z8.Box d L)) (h : U.card ≤ 4) :
    ∃ s b, ∃ R ⊆ C, Pick v s b R ∧ C.card ≤ 196*R.card ∧ ∀ i ∈ U, safe s i := by
  obtain ⟨s,t,n,a,w⟩ := avoid e U h
  let F := fun i => C.filter (safe i)
  have q : C ⊆ F s ∪ F t := by
    intro i m
    by_cases y : safe s i
    · exact mem_union_left _ (mem_filter.mpr ⟨m,y⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨m,Classical.byContradiction fun z => n (unique e y z)⟩)
  have k := (card_le_card q).trans (card_union_le ..)
  obtain ⟨j,r,g⟩ : ∃ j, C.card ≤ 2*(F j).card ∧ ∀ i ∈ U, safe j i := by
    by_cases b : (F s).card ≤ (F t).card
    · exact ⟨t,by omega,w⟩
    exact ⟨s,by omega,a⟩
  obtain ⟨b,R,l,p,f,u⟩ := Fold.select (grid v L) (shade j) (F j)
  exact ⟨j,b,R,l.trans (filter_subset ..),⟨p,f,fun i x => (mem_filter.mp (l x)).2⟩,by omega,g⟩

theorem centers (v : d ≤ 3) (e : 600 ≤ L) (C : Finset (Z8.Box d L)) :
    ∃ s b, ∃ R ⊆ C, Pick v s b R ∧ C.card ≤ 196*R.card := by
  obtain ⟨s,b,R,y,p,g,_⟩ := pick v e C ∅ (by simp)
  exact ⟨s,b,R,y,p,g⟩

end Seam
end HH
