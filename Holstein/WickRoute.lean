module

public import Holstein.WickStep

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wick

open Period Gas Shard Glow
variable {d L n : ℕ} [NeZero L] {v : d ≤ 3}
    {C A B Q M : Finset (Sites d L)} {x y z : Sites d L}
    {F D U V : Glow.Field d L} {e : Roads d L} {s h : ℝ}
    {P : Glow.Field d L →+ ℝ}

theorem stride (v : d ≤ 3) (a : y ∈ C) (b : z ∈ (grid v L).stars y)
    (p : Way C x y n P) : ∃ T, Way C x z (n+1) T := by
  rcases mem_insert.mp b with rfl|m
  · exact ⟨_,p.wait⟩
  rcases mem_union.mp m with r|r <;> obtain ⟨w,t,rfl⟩ := mem_image.mp r <;>
    obtain ⟨k,_,rfl⟩ := mem_image.mp t
  · exact ⟨_,forward (e:=(y,k)) ((mem_touch ..).mpr (.inl a)) p⟩
  let e : Roads d L := (y-Period.shift k,k)
  have t : (streets d L e).2 = y := sub_add_cancel ..
  exact ⟨_,backward (e:=e) ((mem_touch ..).mpr (.inr (by rwa [t]))) (by rwa [t] : Way C x (streets d L e).2 n P)⟩

theorem route (v : d ≤ 3) (l : (grid v L).linked C) (t : x ∈ C) :
    ∀ y ∈ (grid v L).halo C, ∃ T, Way C x y (C.card+1) T := by
  apply (grid v L).reach l (fun y n => ∃ T, Way C x y n T) _ _ t ⟨_,start C x⟩
  · rintro y n ⟨T,g⟩
    exact ⟨_,g.wait⟩
  rintro y a z b n ⟨T,g⟩
  exact stride v a b g

end Wick
end HH
