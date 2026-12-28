module

public import Holstein.SewWire

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sew

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay

variable {W X V : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] {K m : ℕ}
variable {E F : Type} [Fintype E] [Fintype F]


variable (e : V ≃ W) (d : E ≃ F) (g : F → Arc W)

def again (r : Paths m g) : Paths m (pullArcs e d g) :=
  fun i => adapt (same_wire m e d g i) (r (ties m e d i))

theorem net_name (r : Paths m g) :
    rel (change (names m e)) (network K (Relay.wire m g) r) =
      network K (Relay.wire m (pullArcs e d g)) (again e d g r) := by
  rw [network,network,rel_sum]
  exact (Fintype.sum_equiv (ties m e d) _ _ fun i =>
    (at_wire (same_wire m e d g i) _ _).symm).symm

theorem layer_name (r : Paths m g) (h t : ℝ) :
    rel (change (names m e)) (Transition.ham K (Relay.wire m g) r h t) =
      Transition.ham K (Relay.wire m (pullArcs e d g)) (again e d g r) h t := by
  simp only [Transition.ham,Schur.hamAt,Transition.atomic,rel_minus,rel_diagonal,cost_name,
    bias_name,rel_scale,net_name e d g]

theorem raw_name (r : Paths m g) (D : Book ρ₀) (a : W → Color) (u : W → ℂ) (θ : W → ℝ)
    (t : ℝ) (w : W → Pick m) :
    rawTrace m K D g r a u θ t w = rawTrace m K D (pullArcs e d g) (again e d g r)
      (a ∘ e) (u ∘ e) (θ ∘ e) t (w ∘ e) := by
  rw [rawTrace,rawTrace,rel_heat (change (names m e)),rel_scale]
  have p := pad_name ⟨D,m,K,t⟩ e (fun v => ⟨a v,u v,θ v,encode (w v)⟩)
  simp only [pad,Function.comp_def,Tag.selected,decode_encode] at p
  have q (A : Op (State (Atom W m) K)) :
      rel (change (names m e)) (complexify A) = complexify (rel (change (names m e)) A) := rfl
  rw [q,layer_name e d g]
  exact congrArg (fun A => trace (A * _)) p

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem ideal_name (D : Book ρ₀) (a : W → Color) (θ : W → ℝ) :
    ideal D g a θ = ideal D (pullArcs e d g) (a ∘ e) (θ ∘ e) := by
  unfold Relay.ideal
  congr 2
  symm
  exact Fintype.sum_equiv d _ _ fun i => by simp only [edgePay,pullArcs,
    Function.comp_apply,Equiv.apply_symm_apply]

end Sew
end HH
