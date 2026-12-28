module

public import Holstein.ShadowSpan

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (M : Model V S) {A D : Finset V} {B E : Finset (V × V)} {i j : V} {e : V × V}

variable {f : V → ℝ}

theorem plate_radius (a : M.Smooth f) (b : M.Proper E) {w : V × V}
    (p : e ∈ E) (q : w ∈ E) : |f e.1-f w.1| ≤ 3*(E.card:ℝ) := by
  let A (n : ℕ) := E.filter (fun u => |f e.1 - f u.1| ≤ 3*(n:ℝ))
  have h (n) : e ∈ A n := mem_filter.mpr ⟨p,by rw [sub_self,abs_zero];positivity⟩
  have l (n : ℕ) : A n ≠ E → ∃ k ∈ A (n+1), k ∉ A n := by
    intro d
    by_contra! g
    have s (r v) (u : r ∈ A n) (x : v ∈ E) (y : M.touch r v) : v ∈ A n := by
      apply g
      obtain ⟨i,j⟩ := mem_filter.mp u
      exact mem_filter.mpr ⟨x,by
        push_cast
        linarith only [j,M.across_smooth a (b.2.1 i) (b.2.1 x) y,
          abs_sub_le (f e.1) (f r.1) (f v.1)]⟩
    refine d (Subset.antisymm (filter_subset _ _) (fun k v => ?_))
    have j := b.2.2 _ p _ v (fun u => decide (u ∈ A n)) (fun r u t y o =>
      decide_eq_decide.mpr ⟨fun m => s _ _ m y o,fun m => s _ _ m u (M.touch_sym o)⟩)
    simpa [h] using j
  have d (n : ℕ) : A n = E ∨ n < (A n).card := by
    induction n with
    | zero => exact .inr (card_pos.mpr ⟨e,h 0⟩)
    | succ n ih =>
      have u : A n ⊆ A (n+1) := fun k v => mem_filter.mpr
        ⟨(mem_filter.mp v).1,(mem_filter.mp v).2.trans (by push_cast;linarith)⟩
      rcases ih with r|r
      · exact .inl (Subset.antisymm (filter_subset _ _) (r ▸ u))
      by_cases y : A n = E
      · exact .inl (Subset.antisymm (filter_subset _ _) (y ▸ u))
      obtain ⟨k,v,t⟩ := l n y
      exact .inr (lt_of_le_of_lt (Nat.succ_le_of_lt r)
        (card_lt_card ⟨u,fun x => t (x v)⟩))
  have j := (d E.card).resolve_right (not_lt.mpr (card_le_card (filter_subset _ _)))
  exact (mem_filter.mp (show w ∈ A E.card by rw [j];exact q)).2

end Wall.Model
end HH
