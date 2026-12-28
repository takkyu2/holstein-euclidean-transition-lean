module

public import Holstein.BloomSparse

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Gas.Net

open Wall
variable {V : Type} [DecidableEq V] (G : Net V)
    {A B C D : Finset V} {i j : V} {w u t : Finset V → ℝ} {p r : ℝ}
open scoped Classical

theorem grow (u : G.linked C) (P : V → ℕ → Prop)
    (mono : ∀ i n, P i n → P i (n+1))
    (step : ∀ i ∈ C, ∀ j ∈ G.stars i, ∀ n, P i n → P j (n+1))
    (a : A ⊆ C) (s : A.Nonempty) (p : ∀ i ∈ A, P i A.card) :
    ∀ i ∈ C, P i C.card := by
  induction num : (C \ A).card using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases v : A = C
    · rwa [v] at p
    obtain ⟨i,r,j,t,g,k,-⟩ := u A a s v
    have w : (C \ insert j A).card < n := by
      rw [← num]
      apply card_lt_card
      refine ⟨fun x b => ?_,fun f => (mem_sdiff.mp (f (mem_sdiff.mpr ⟨t,g⟩))).2 (mem_insert_self ..)⟩
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp b).1,fun h => (mem_sdiff.mp b).2 (mem_insert_of_mem h)⟩
    refine ih _ w (insert_subset t a) (insert_nonempty ..) ?_ rfl
    rw [card_insert_of_notMem g]
    intro x z
    rcases mem_insert.mp z with rfl|b
    · exact step i (a r) _ k _ (p _ r)
    exact mono _ _ (p _ b)

theorem reach (u : G.linked C) (P : V → ℕ → Prop)
    (mono : ∀ i n, P i n → P i (n+1))
    (step : ∀ i ∈ C, ∀ j ∈ G.stars i, ∀ n, P i n → P j (n+1))
    (a : i ∈ C) (p : P i 1) :
    ∀ j ∈ G.halo C, P j (C.card+1) := by
  have t := G.grow u P mono step (singleton_subset_iff.mpr a) (singleton_nonempty _) (by simpa using p)
  intro j k
  obtain ⟨x,b,h⟩ := G.halo_mem.mp k
  exact step x b _ h _ (t x b)

end Gas.Net
end HH
