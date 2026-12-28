module

public import Holstein.TiltSections

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard

open Macro Tri Wall Wall.Model
variable {d m : ℕ} [NeZero m] {c t k u v q z a b : ℝ}

/-- The same corner selects the two sides at every fixed nonzero
separation from it. The volume threshold may depend on the separation. -/
theorem chosen (D : Junction) (hc : 1000000 ≤ D.c) (ht : 0 < t) (hb : 1 ≤ beta D.c m t)
    (w : DensityStep d m D.c t (atTilt m D.c (D.h m) t (Period.slope D) u) (zc D.x D.y) D.s.1)
    (e : v ≠ u)
    (a : 2 ≤ d) (b : d ≤ 3) (r : D.r = Ratio d D.c D.x D.y D.s)
    (p : ∀ᶠ K in atTop, ∃ ε, Precise ⟨D,m,K,t⟩ ε)
    (g : u ∈ zone (32*D.c)) (h : v ∈ zone (32*D.c)) {N : ℕ} [NeZero N] (s : 2*m < N) :
    ∀ᶠ n in atTop, ∀ᶠ K in atTop, ∃ f : Gas.Activities d N (phaseIndex n+3),
      Gas.Diagram D.c b (Gas.activities f) ∧ Period.Realized ⟨D,m,K,t⟩ f ∧
        Favor D.meet (Gas.remainder b (Gas.activities f)) u v := by
  filter_upwards [phase_large.eventually (section_floor D hc ht hb w e)] with n y
  filter_upwards [p,y] with K t₀ f₀
  obtain ⟨ε,k⟩ := t₀
  obtain ⟨z,x⟩ := Shard.periodic (N:=N) b (phase_shape n).1 (phase_shape n).2
    ⟨D,m,K,t⟩ a hc ht k
  refine ⟨_,z,x,?_⟩
  rw [realize_cost D _ K s b r ht z x h,realize_cost D _ K s b r ht z x g,
    add_sub_add_right_eq_sub] at f₀
  exact f₀

end Z8
end HH
