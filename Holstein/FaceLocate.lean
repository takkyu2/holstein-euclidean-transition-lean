module

public import Holstein.FaceCatalogue

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {d L : ℕ} [NeZero L] {S : Type}
variable (M : Model (Z8.Box d L) S) {i j : Z8.Box d L} {B E : Finset (Z8.Box d L × Z8.Box d L)}

theorem locate {z : Z8.Box d L → ℝ} {t r : Z8.Box d L}
    (u : M.dirs = axes d L) (m : 2 ≤ d)
    (l : M.Lane (openBox d L) t r) (h : z i ≠ z j) :
    ∃ k ∈ Icc 1 M.links.card, ∃ H ∈ M.closeSets i j t k, H.card = k ∧ H ⊆ M.bad z := by
  have w : ∃ k, ∃ e ∈ M.origins i j t (M.partOf z k).card, e ∈ M.partOf z k := by
    by_cases g : ∀ k, 2*(M.partOf z k).card < L
    · have a (k) := M.short_exact u m (g k)
      obtain ⟨k,b⟩ := M.potential_split (M.axis_span u) h a
      obtain ⟨F,d⟩ := a k
      have q : M.seam (M.drawer z k) = M.partOf z k := M.exact_cut d
      have c : M.Joined (M.seam (M.drawer z k)) := q.symm ▸ M.joins _ _
      have n : (M.seam (M.drawer z k)).Nonempty := by
        by_contra e
        exact b (M.everywhere (M.axis_span u) (g:=M.drawer z k)
          (fun e' v => not_not.mp fun t => e ⟨e',mem_filter.mpr ⟨v,t⟩⟩) i j)
      have p := M.near_face u l (by rw [q];exact g k) c n b
      rw [q] at p
      exact ⟨k,by rw [origins,ite_eq_left (g k)];exact p⟩
    push Not at g
    obtain ⟨k,v⟩ := g
    have b := NeZero.pos L
    obtain ⟨e,g⟩ := card_pos.mp (show 0 < (M.partOf z k).card by omega)
    exact ⟨k,e,by rw [origins,ite_eq_right (by omega)];exact (M.on_part g).1,g⟩
  obtain ⟨k,e,p,g⟩ := w
  have s : M.partOf z k ⊆ M.links := fun _ a => (M.on_part a).1
  exact ⟨_,mem_Icc.mpr ⟨card_pos.mpr ⟨_,g⟩,card_le_card s⟩,_,mem_biUnion.mpr
    ⟨e,p,tour _ (M.raw_growth (M.joins _ _) s) g⟩,rfl,fun _ a => (mem_filter.mp a).1⟩

end Wall.Model
end HH
