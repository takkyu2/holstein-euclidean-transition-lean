module

public import Holstein.Cuts

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] [Fintype S]
variable (M : Model V S) {A D : Finset V} {a : Phase.Color}
    {δ η K R w : ℝ} {p q : Dist (V → S)}

open scoped Classical

variable {r : Equiv.Perm S} {e : V × V}

def OnRim (D : Finset V) (a : Phase.Color) (δ : ℝ) (q : Dist (V → S)) :=
  ∀ e ∈ M.leaves D, ∀ i ∈ ({e.1,dst e} : Finset V), i ∉ D →
    q.prob (fun x => M.col (x i) ≠ a) ≤ δ

theorem full_rim (g : M.Concentrated Dᶜ a δ q) : M.OnRim D a δ q :=
  fun _ _ i _ u => g i (mem_compl.mpr u)

omit [AddCommGroup V] in
theorem join_constraint (u : M.Concentrated D a δ p) (v : M.Concentrated Dᶜ a δ q) :
    M.Concentrated univ a δ (splice p q D) := by
  intro i _
  rw [← M.avg_miss,splice_avg]
  by_cases h : i ∈ D
  · simp only [paste,ite_eq_left h,q.const,M.avg_miss]
    exact u i h
  · simp only [paste,ite_eq_right h,p.const,M.avg_miss]
    exact v i (mem_compl.mpr h)

theorem local_exposure (u : M.Concentrated D a δ p) (v : M.OnRim D a δ q)
    (g : e ∈ M.leaves D) (i : V) (z : i ∈ ({e.1,dst e} : Finset V)) :
    (splice p q D).avg (fun x => M.miss a (x i)) ≤ δ := by
  rw [splice_avg]
  by_cases h : i ∈ D
  · simp only [paste,ite_eq_left h,q.const,M.avg_miss]
    exact u i h
  · simp only [paste,ite_eq_right h,p.const,M.avg_miss]
    exact v e g i z h

omit [Fintype S] in
theorem one_exposure (h : M.Control K R η r) (g : e ∈ M.leaves D)
    (a : Phase.Color) (x y : V → S) :
    let u := paste D x y
    M.expense u e + M.expense (paste D (r ∘ x) y) e ≤
      2 * (quarter K a + R * (M.miss a (u e.1) + M.miss a (u (dst e)))) := by
  have v := (mem_filter.mp g).2
  by_cases b : e.1 ∈ D
  · have c : dst e ∉ D := fun j => v ⟨fun _ => j,fun _ => b⟩
    simp only [expense,paste,b,c,ite_true,ite_false,Function.comp_apply]
    exact h.mean a _ _
  · have c : dst e ∈ D := by by_contra w;exact v (iff_of_false b w)
    simp only [expense,paste,b,c,ite_true,ite_false,Function.comp_apply]
    have k := h.rel (r (y e.1)) (x (dst e))
    rw [h.square] at k
    rw [k]
    exact h.mean a _ _

end Model

end Wall
end HH
