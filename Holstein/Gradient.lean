module

public import Holstein.Firm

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

def Closed (ω : V → V → ℝ) :=
  ∀ i, ∀ t ∈ M.dirs, ∀ s ∈ M.dirs, ω i t + ω (i+t) s = ω i s + ω (i+s) t

def Lifted (ω : V → V → ℝ) (u : V) :=
  ∃ f : V → ℝ, ∀ i, ∀ t ∈ M.dirs, f (i+t) - f i = ω (i+u) t - ω i t

variable {ω : V → V → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem all_moves (s : M.Spans) (a : M.Closed ω) : ∀ u, M.Lifted ω u := by
  refine s (M.Lifted ω) ⟨fun _ => 0,by simp⟩ ?_
  rintro u t ht ⟨f,l⟩
  refine ⟨fun i => f i + ω (i+u) t,fun i r hr => ?_⟩
  dsimp only
  rw [add_right_comm i r u,← add_assoc i u t]
  linarith only [l i r hr,a (i+u) r hr t ht]

def circulation (ω : V → V → ℝ) (t : V) := (∑ i, ω i t) / size V

omit [DecidableEq V] in
theorem average_primitive (s : M.Spans) (a : M.Closed ω) :
    ∃ F : V → ℝ, ∀ i, ∀ t ∈ M.dirs, F (i+t) - F i = ω i t - circulation ω t := by
  choose f h using M.all_moves s a
  refine ⟨fun i => -(∑ u, f u i)/size V,fun i t ht => ?_⟩
  have v : ∑ u, (f u (i+t) - f u i) = (∑ u, ω u t) - size V * ω i t := by
    simp only [h _ i t ht,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,size]
    rw [show (∑ u, ω (i+u) t) = ∑ u, ω u t from
      Fintype.sum_equiv (Equiv.addLeft i) _ _ fun _ => rfl]
  rw [sum_sub_distrib] at v
  rw [circulation]
  have e := (size_pos V).ne'
  field_simp
  linarith only [v]

end Model

end Wall
end HH
