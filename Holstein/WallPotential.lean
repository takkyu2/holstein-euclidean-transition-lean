module

public import Holstein.Curl

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (M : Model V S) {A D : Finset V} {a : Phase.Color}
    {B E : Finset (V × V)} {i j : V} {e e' : V × V}
open scoped Classical

variable {z F : V → ℝ} {k : V × V}

def Gradient (z : V → ℝ) (k : V × V) (F : V → ℝ) :=
  ∀ i, ∀ t ∈ M.dirs, F (i+t)-F i = M.differential z k i t

theorem build_potential (s : M.Spans) (thin : M.Thin D)
    (h : ∀ e ∈ M.bad z, e.1 ∈ D) (k : V × V) : ∃ F, M.Gradient z k F := by
  refine M.primitive s (M.closed_part z k) thin ?_
  intro i t hi
  rw [differential,ite_eq_right]
  exact fun g => hi (h _ (mem_filter.mp g).1)

theorem diff_sum (z : V → ℝ) (i : V) {t : V} (ht : t ∈ M.dirs) :
    ∑ k, M.differential z k i t = z (i+t)-z i := by
  by_cases e : z i = z (i+t)
  · simp [differential,e]
  have g : (i,t) ∈ M.bad z := mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,ht⟩,e⟩
  simp [differential,partOf,clump,g]

theorem separating (s : M.Spans) (thin : M.Thin D)
    (h : ∀ e ∈ M.bad z, e.1 ∈ D) (v : z i ≠ z j) :
    ∃ k F, M.Gradient z k F ∧ F i ≠ F j := by
  choose G g using M.build_potential s thin h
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
  have b : (∑ k, G k i) = ∑ k, G k j := sum_congr rfl fun k _ => e k (G k) (g k)
  unfold f at a
  exact v (by linarith only [a,b])

end Model

end Wall
end HH
