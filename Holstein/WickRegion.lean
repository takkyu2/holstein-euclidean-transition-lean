module

public import Holstein.WickArea
public import Holstein.WickLocalTerm

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wick

open Period Gas Shard Glow Grove
variable {d L n : ℕ} [NeZero L] {v : d ≤ 3}
    {C A B Q M : Finset (Sites d L)} {x y z : Sites d L}
    {F D U V : Glow.Field d L} {e : Roads d L} {s h : ℝ}
    {P : Glow.Field d L →+ ℝ}
variable {p : ℝ} {w : (Roads d L → ℝ) → Finset (Sites d L) → ℝ}
    {k : ℝ} {Y : Finset (Sites d L)} {l : List (Grove.Token d L)}
    {I T : Finset (Roads d L)}

theorem cover (C : Finset (Sites d L)) (v : d ≤ 3) :
    incident C ⊆ foot ((grid v L).halo C) :=
  fun _ t => mem_product.mpr ⟨(both_near v t).1,mem_univ _⟩

theorem Good.region (a : Good v C) (h : 3 ≤ L) (t : Plan k Y l)
    (u : (grid v L).halo C ⊆ cores Y l) : ∃ I ∈ regions Y l, incident C ⊆ I := by
  have s (A : Finset (Sites d L)) (e : (grid v L).halo C ⊆ A) : incident C ⊆ foot A :=
    fun _ w => mem_product.mpr ⟨e (mem_product.mp (cover C v w)).1,mem_univ _⟩
  induction l with
  | nil => exact ⟨foot Y,mem_singleton_self _,s Y u⟩
  | cons b l ih =>
    rw [cores] at u
    have j := area_split v h t.head.1 t.head.2
    obtain ⟨x,r⟩ := a.filled
    have f := ((grid v L).extend C).trans u
    rcases mem_union.mp (f r) with m|m
    · have w := (grid v L).largest ((grid v L).apart_remove j) a.connected m r f
      exact ⟨foot b.core,mem_insert_self ..,s _ (halo_side j w u)⟩
    rw [union_comm] at u f
    have i := (grid v L).reverse j
    have w := (grid v L).largest ((grid v L).apart_remove i) a.connected m r f
    obtain ⟨I,g,d⟩ := ih t.tail (halo_side i w u)
    exact ⟨I,mem_insert_of_mem g,d⟩

theorem Faithful.sep (f : Faithful v p w) (a : Good v C) (h : 3 ≤ L) (t : Plan k Y l)
    (u : (grid v L).halo C ⊆ cores Y l) (e : Clean (regions Y l) I) :
    Globe.Separates I (term p w C) := by
  obtain ⟨T,r,b⟩ := a.region h t u
  apply (f.near a).clean (show Globe.Separates I 0 by intro x t _ s _;simp [Wave.rect])
  exact (e T r).imp (fun g => b.trans g) (fun g => g.mono_left b)

end Wick
end HH
