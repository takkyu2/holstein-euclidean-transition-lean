module

public import Holstein.MaskPhysical

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard

open Macro Tri Wall Wall.Model
variable {d m : ℕ} [NeZero m] {c t k u v q z a b : ℝ}

theorem selected_charge (D : Junction) (hc : 1000000 ≤ D.c) (ht : 0 < t) (hb : 1 ≤ beta D.c m t)
    (w : DensityStep d m D.c t (atTilt m D.c (D.h m) t (Period.slope D) u) (zc D.x D.y) D.s.1)
    (e : v < u)
    (a : 2 ≤ d) (b : d ≤ 3) (r : D.r = Ratio d D.c D.x D.y D.s)
    (p : ∀ᶠ K in atTop, ∃ ε, Precise ⟨D,m,K,t⟩ ε)
    (g : u ∈ zone (32*D.c)) (h : v ∈ zone (32*D.c)) :
    ∀ᶠ n in atTop, ∀ x y : Box d (phaseIndex n+3), 6/25 ≤
      staggered m t (beta D.c m t) (atTilt m D.c (D.h m) t (Period.slope D) v) x y := by
  filter_upwards [chosen D hc ht hb w e.ne a b r p g h (N:=2*m+1) (by omega)] with n q x y
  refine ge_of_tendsto (staggered_limit (phase_shape n).1 hb x y) ?_
  filter_upwards [q] with K f
  obtain ⟨F,z,i,o⟩ := f
  let R : Run := ⟨D,m,K,t⟩
  have : NeZero R.m := inferInstanceAs (NeZero m)
  have j := Period.lower_charge R (show 2*m < 2*m+1 by omega) r (phase_shape n).1 ht z i v h
    g e a hc o x y
  rw [Period.clock] at j
  exact j

end Z8
end HH
