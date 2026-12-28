module

public import Holstein.LoopWall

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {M : Type} [AddCommGroup M] {f g : Sites d L → M}
variable {u v : Fin d → Sites d L → M} {q : Fin d → Fin d → Sites d L → M}

variable {l : List (Fin d)}

theorem Local.support (s : Local a r q) (l : List (Fin d)) (i : Fin d) :
    confined a r (spanOut a l q i) := by
  induction l generalizing q with
  | nil => exact fun _ _ => rfl
  | cons k l ih =>
    intro x h
    simp only [spanOut,Pi.add_apply,part,(s.held i k).H k x h,ih (s.retain k) x h,add_zero]

theorem Local.vanish (s : Local a r q) (z : q i j = 0) (l : List (Fin d)) :
    leftOver a l q i j = 0 := by
  induction l generalizing q with
  | nil => exact z
  | cons k l ih => exact ih (s.retain k) (rest_keep s.toClosed a k z)

theorem Local.drop (s : Local a r q) (l : List (Fin d)) (m : k ∈ l)
    (u : k ≠ i) (v : k ≠ j) : leftOver a l q i j = 0 := by
  induction l generalizing q with
  | nil => simp at m
  | cons t l ih =>
    obtain rfl|w := List.mem_cons.mp m
    · exact (s.retain _).vanish (s.zero_off u v) _
    exact ih (s.retain t) w

theorem Local.solve (s : Local a r q) (p : 3 ≤ d) :
    C (spanOut a univ.toList q) = q := by
  have t : leftOver a univ.toList q = 0 := by
    funext i j
    obtain ⟨k,h⟩ : ∃ k : Fin d, k ∉ ({i,j} : Finset (Fin d)) := by
      by_contra! w
      have y := card_le_card (show univ ⊆ ({i,j}:Finset (Fin d)) from fun a _ => w a)
      rw [card_univ,Fintype.card_fin] at y
      have z := card_insert_le i ({j}:Finset (Fin d));rw [card_singleton] at z;omega
    simp only [mem_insert,mem_singleton,not_or] at h
    exact s.drop _ (by simp : k ∈ univ.toList) h.1 h.2
  rw [balance] at t
  exact (sub_eq_zero.mp t).symm

end Loop
end HH
