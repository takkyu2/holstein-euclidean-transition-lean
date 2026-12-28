module

public import Holstein.FaceAnchor

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (M : Model V S) {A D : Finset V} {B E : Finset (V × V)} {i j : V} {e : V × V}

theorem raw_growth (g : M.Joined E) (s : E ⊆ M.links) : Grows M.along E := by
  intro A h t v
  obtain ⟨e,d⟩ := t
  by_contra k
  have a (p q) (hp : p ∈ E) (hq : q ∈ E)
      (m : M.touch p q) (b : p ∈ A) : q ∈ A := by
    by_contra z
    exact k ⟨_,b,_,hq,z,M.touches_in (s hq) m,M.touches_in (s hp) (M.touch_sym m)⟩
  apply v
  apply Subset.antisymm h
  intro y t
  have o := g e (h d) y t (fun u => decide (u ∈ A)) (fun p hp q hq j =>
    by simp only [decide_eq_decide];exact ⟨a _ _ hp hq j,a _ _ hq hp (M.touch_sym j)⟩)
  simpa [d] using o

theorem potential_split {z : V → ℝ} (s : M.Spans) (v : z i ≠ z j)
    (h : ∀ k, ∃ F, M.Gradient z k F) :
    ∃ k, M.regions (M.partOf z k) i ≠ M.regions (M.partOf z k) j := by
  choose G g using h
  let f := fun x => z x - ∑ k, G k x
  have w : ∀ e ∈ M.links, f e.1 = f (dst e) := by
    rintro ⟨x,t⟩ ht
    have l := (mem_product.mp ht).2
    have q := M.diff_sum z x l
    simp_rw [fun k => (g k x t l).symm] at q
    rw [sum_sub_distrib] at q
    change z x - (∑ k, G k x) = z (x+t) - ∑ k, G k (x+t)
    linarith only [q]
  by_contra! e
  have a := M.everywhere s w i j
  have b : (∑ k, G k i) = ∑ k, G k j :=
    sum_congr rfl fun k _ => M.constant_piece (g k) (e k)
  unfold f at a
  exact v (by linarith only [a,b])

end Wall.Model
end HH
