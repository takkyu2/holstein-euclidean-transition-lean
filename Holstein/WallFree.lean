module

public import Holstein.WallCosts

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

variable {f : V → V} {o : V} {labels : V → Phase.Color}

variable {r : Equiv.Perm S} {κ : ℝ}

theorem frame_rim (g : 0 ≤ δ) (o : V) (l : ∀ x, 0 < p.w x → M.Painted f labels x) :
    M.OnRim (outside f o) (labels o) δ p := by
  intro e a i b c
  have h : e ∈ M.seam f := by
    obtain ⟨d,u⟩ := mem_filter.mp a
    simp only [outside,mem_compl,mem_patch] at u
    exact mem_filter.mpr ⟨d,fun t => by rw [t] at u;simp at u⟩
  have v : f i = o := by simpa [outside] using c
  rw [← M.avg_miss]
  apply p.bound
  intro x hx
  have t : M.col (x i) = labels o := by
    rw [← v]
    simp only [mem_insert,mem_singleton] at b
    rcases b with rfl|rfl
    · exact (l x hx e h).1
    · exact (l x hx e h).2.1
  simpa [miss,t] using g

theorem drop (h : M.Control K R η r) (v : M.Balanced δ w) (s : M.Strong K R δ η κ)
    (g : 0 ≤ δ) (l : ∀ x, 0 < p.w x → M.Painted f labels x)
    (u : ∀ i, i ≠ o → M.Concentrated (patch f i) (labels i) δ p) :
    ∃ z, M.payoff univ p + (M.seam f).card * κ ≤ M.payoff univ (splice z p (outside f o)) := by
  obtain ⟨⟨q,k⟩,b⟩ := v (labels o)
  obtain ⟨z,_,t⟩ := M.region_lower h k (M.frame_rim g o l)
  rw [b,outside,compl_compl,M.area_flip] at t
  have j := M.charge_inside h v p u
  have d := M.split_payoff f p
  have a := p.below fun x y => M.painted_cost s (l x y)
  rw [← add_sum_erase _ _ (mem_univ o)] at a
  unfold outside at *
  exact ⟨z,by linarith only [a,j,d,t]⟩

end Model

end Wall
end HH
