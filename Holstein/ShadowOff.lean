module

public import Holstein.ShadowRay

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {d L : ℕ} [NeZero L] {S : Type}
variable (M : Model (Z8.Box d L) S) {i j : Z8.Box d L} {B E : Finset (Z8.Box d L × Z8.Box d L)}
open Web
variable {t r : Z8.Box d L} {z : Z8.Box d L → ℝ}

def shadowed (t : Z8.Box d L) (z : Z8.Box d L → ℝ) :=
  (M.plates z).biUnion (M.footprint t)

theorem inside_plate {k : Z8.Box d L × Z8.Box d L} (h : (M.partOf z k).Nonempty) :
    M.partOf z k ∈ M.plates z := M.is_plate.mpr ⟨h,k,rfl⟩

theorem off_all (q : i ∉ M.shadowed t z) (k : Z8.Box d L × Z8.Box d L) :
    2*(M.partOf z k).card < L ∧ ∀ n < (M.partOf z k).card, (i+n • t,t) ∉ M.partOf z k := by
  rcases (M.partOf z k).eq_empty_or_nonempty with d|d
  · simp [d,NeZero.pos L]
  have j := M.inside_plate d
  have g : i ∉ M.footprint t (M.partOf z k) := fun r => q (mem_biUnion.mpr ⟨_,j,r⟩)
  rw [footprint,ite_eq_left (M.plate_properties j).1] at g
  split at g
  · next v => exact ⟨v,fun n h y => g (mem_filter.mpr ⟨mem_univ _,n,h,y⟩)⟩
  exact (g (mem_univ _)).elim

theorem exterior (u : M.dirs = axes d L) (m : 2 ≤ d)
    (l : M.Lane (openBox d L) t r)
    (p : i ∉ M.shadowed t z) (q : j ∉ M.shadowed t z) : z i = z j := by
  by_contra h
  have a (k) := M.short_exact u m (M.off_all p k).1
  obtain ⟨k,b⟩ := M.potential_split (M.axis_span u) h a
  obtain ⟨F,d⟩ := a k
  have c : M.seam (M.drawer z k) = M.partOf z k := M.exact_cut d
  have n : (M.seam (M.drawer z k)).Nonempty := by
    by_contra e
    exact b (M.everywhere (M.axis_span u) (g:=M.drawer z k)
      (fun e' v => not_not.mp fun y => e ⟨e',mem_filter.mpr ⟨v,y⟩⟩) i j)
  have w := M.near_face u l (by rw [c];exact (M.off_all p k).1)
    (show M.Joined (M.seam (M.drawer z k)) by rw [c];exact M.joins _ _) n b
  rw [c] at w
  obtain ⟨e,v,g⟩ := w
  rcases mem_union.mp v with j|j <;> obtain ⟨s,d,rfl⟩ := mem_image.mp j
  · exact (M.off_all p k).2 s (mem_range.mp d) g
  exact (M.off_all q k).2 s (mem_range.mp d) g

end Wall.Model
end HH
