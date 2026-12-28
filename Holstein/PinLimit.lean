module

public import Holstein.PinRestore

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

variable {x y z : V → S} {r : Equiv.Perm S} {κ : ℝ}

theorem patch_limit {i : V} (b : ∀ j ∈ patch f i, M.freeSite D j)
    (g : M.Limited (patch f i) δ) (t : ∃ x, M.pattern D a y f labels x) :
    M.Concentrated (patch f i) (labels i) δ
      (boltz (M.energy univ) (M.pattern D a y f labels) t) := by
  intro v hv
  let z := t.choose
  refine split_event (paste (patch f i) z) _ ?_
  intro u hu k
  have e : (fun x => M.pattern D a y f labels x ∧
      paste (patch f i) z x = paste (patch f i) z u) = M.Pinned (patch f i) (labels i) u := by
    funext j
    exact propext (by rw [same_fixed];exact M.restore hu b)
  rw [subevent]
  have j : ∃ x, M.Pinned (patch f i) (labels i) u x := by rw [← e]; exact k
  have l := (subevent j _ _).mp (g (labels i) u j v hv)
  rw [← e] at l
  exact l

theorem pattern_prob (h : M.Control K R η r) (v : M.Balanced δ w)
    (s : M.Strong K R δ η κ) (g : 0 ≤ δ)
    (inside : ∀ j, f j ≠ o → M.freeSite D j)
    (u : ∀ i, i ≠ o → M.Limited (patch f i) δ)
    (a : Phase.Color) (y : V → S) (labels : V → Phase.Color) :
    normZ (M.energy univ) (M.pattern D a y f labels) ≤
      exp (-((M.seam f).card:ℝ)*κ) * normZ (M.energy univ) (M.Pinned D a y) := by
  refine M.interface (o:=o) h v s g (labels:=labels) (fun _ t => t.2) ?_
    (fun t i e => M.patch_limit ?_ (u i e) t)
  · exact fun _ _ t j => M.preserve_pins t.1 (fun k q =>
      j k ((mem_patch ..).mpr (not_not.mp fun l => q (inside k l))))
  · intro j hj
    exact inside j ((mem_patch ..).mp hj ▸ e)

end Model

end Wall
end HH
