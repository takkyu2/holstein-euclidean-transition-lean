module

public import Holstein.RelayUniform

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Relay

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle Transition

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {m K : ℕ}
    (D : Book ρ₀) (a : V → Color) (θ : V → ℝ)


abbrev stages := (𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter ℕ)

def Ready (D : Book ρ₀) (m K : ℕ) (t B ε : ℝ) (g : E → Arc V) : Prop :=
  ∀ (r : Paths m g) (a : V → Color) (u : V → ℂ) (θ : V → ℝ) (w : V → Pick m),
    (∀ v, ‖u v‖ ≤ B) → (∀ v, |θ v| ≤ B) →
    ‖rawTrace m K D g r a u θ t w - ideal D g a θ‖ < ε

theorem block {g : E → Arc V} (s : distinct g) {B ε : ℝ} (b : 0 ≤ B) (v : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ p in stages, Ready D m p.2 p.1 B ε g := by
  let S : Set (Params V) := Metric.closedBall 0 B
  have k : IsCompact S := isCompact_closedBall _ _
  filter_upwards [eventually_gt_atTop 0,spin_close D g k (half_pos v)] with m n l
  let : NeZero m := ⟨n.ne'⟩
  filter_upwards [raw_close D m s k (half_pos v)] with p h r a u θ w e f
  have q : (u,θ) ∈ S := by
    change (u,θ) ∈ Metric.closedBall (0 : Params V) B
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,
      pi_norm_le_iff_of_nonneg b,pi_norm_le_iff_of_nonneg b]
    exact ⟨e,fun x => (Real.norm_eq_abs _).trans_le (f x)⟩
  have z := norm_sub_le_norm_sub_add_norm_sub (rawTrace m p.2 D g r a u θ p.1 w)
    (spinTrace m D g a u θ) (ideal D g a θ)
  exact z.trans_lt ((add_lt_add (h r a w (u,θ) q) (l a (u,θ) q)).trans_eq (add_halves ε))

end Relay
end HH
