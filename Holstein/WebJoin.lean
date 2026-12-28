module

public import Holstein.WebMarks

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Web

open Phase

open scoped Classical
variable {V I X : Type} [Fintype V] [DecidableEq V] [Fintype I] [Fintype X]
    {R : I → Finset V} {G : Gas.Net V} {f : V → ℝ} {cost price : I → ℝ}
    {live : X → Finset I} {p : Dist X} {q : X → Dist (Finset V)}

omit [Fintype V] [Fintype I] in
theorem star_lift {A : Finset V} {B : Finset I} {i j : V}
    (s : A ⊆ B.biUnion R) (u : Reach G.stars A i j) : Reach (fan G R) B i j := by
  intro w b
  refine u w fun a h k e t v => ?_
  obtain ⟨c,y,g⟩ := mem_biUnion.mp (s h)
  exact b c y _ (G.halo_mem.mpr ⟨_,g,e⟩) _ (G.halo_mem.mpr ⟨_,g,v⟩)

omit [Fintype V] [Fintype I] in
theorem lift_more {A D : Finset V} {B : Finset I} {i j : V}
    (s : A ⊆ B.biUnion R) (u : Reach G.stars (A ∪ D) i j) :
    Reach (fan G (Sum.elim R seed)) (B.disjSum D) i j := by
  refine star_lift ?_ u
  intro x h
  rcases mem_union.mp h with l|l
  · obtain ⟨a,t,v⟩ := mem_biUnion.mp (s l)
    exact mem_biUnion.mpr ⟨.inl a,inl_mem_disjSum.mpr t,v⟩
  exact mem_biUnion.mpr ⟨.inr x,inr_mem_disjSum.mpr l,mem_singleton_self _⟩

theorem active_reach (w : Sparse p live cost) (n : ∀ a, 0 ≤ cost a)
    (s : ∀ x B, (q x).prob (fun D => B ⊆ D) ≤ (3*dust)^B.card)
    (g : Gentle G f) (z : Pays R f price) (r : Margin R cost price)
    (i j : V) :
    (p.extend q).prob (fun x => Reach
      (fan G (Sum.elim R seed)) ((live x.1).disjSum x.2) i j) ≤ exp (f j - f i) := by
  have l (x) : Sparse (q x) id (fine V) := by
    intro B
    simpa [fine] using s x B
  have a : ∀ c : I ⊕ V, 0 ≤ Sum.elim cost (fine V) c := by
    intro c
    cases c
    · exact n _
    exact mul_nonneg (by norm_num) dust_pos.le
  exact reach_bound (merge_sparse w l) a
    (load_bound a g (z.both (seed_pays _)) (glue r (seed_margin _))) i j

end Wall.Web
end HH
