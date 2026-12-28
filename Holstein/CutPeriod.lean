module

public import Holstein.Gradient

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

def Thin (D : Finset V) := ∀ t ∈ M.dirs, ∃ i, ∀ n : ℕ, i+n • t ∉ D

variable {ω : V → V → ℝ}

omit [DecidableEq V] in
theorem primitive (s : M.Spans) (a : M.Closed ω)
    (b : M.Thin D) (l : ∀ i t, i ∉ D → ω i t = 0) :
    ∃ F : V → ℝ, ∀ i, ∀ t ∈ M.dirs, F (i+t) - F i = ω i t := by
  obtain ⟨F,h⟩ := M.average_primitive s a
  refine ⟨F,fun i t ht => ?_⟩
  obtain ⟨j,g⟩ := b t ht
  have w (n : ℕ) : F (j+n • t) - F j = -(n:ℝ)*circulation ω t := by
    induction n with
    | zero => simp
    | succ n ih =>
      have v := h (j+n • t) t ht
      rw [l _ _ (g n)] at v
      rw [succ_nsmul,← add_assoc,Nat.cast_succ]
      linarith only [v,ih]
  have e := w (Fintype.card V)
  rw [card_nsmul_eq_zero,add_zero,sub_self] at e
  have p : circulation ω t = 0 :=
    (mul_eq_zero.mp e.symm).resolve_left (neg_ne_zero.mpr (size_pos V).ne')
  rw [h _ _ ht,p,sub_zero]

end Model

end Wall
end HH
