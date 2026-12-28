module

public import Holstein.PhysicalPrecision

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard

open Macro Wall.Model
variable {d m : ℕ} [NeZero m] {t : ℝ}

theorem drop_cutoff (D : Junction) (hc : 1000000 ≤ D.c) (a : 2 ≤ d) (v : d ≤ 3)
    (r : D.r = Ratio d D.c D.x D.y D.s) (l : 100000 ≤ m) (b : 1 ≤ D.h m)
    (ht : 0 < t) (hb : 1 ≤ beta D.c m t)
    (h : ∀ᶠ K in atTop, ∃ ε, Precise ⟨D,m,K,t⟩ ε) :
    ∃ u ∈ Wall.Model.middle (32*D.c),
      DensityStep d m D.c t (atTilt m D.c (D.h m) t (Period.slope D) u) (zc D.x D.y) D.s.1 := by
  apply Period.from_diagrams (N:=2*m+1) D (by omega) hc a v r l ht hb b
  intro L _ w e
  filter_upwards [h] with K i
  obtain ⟨ε,u⟩ := i
  exact ⟨_,Shard.periodic v w e ⟨D,m,K,t⟩ a hc ht u⟩

theorem step (D : Junction) (hc : 1000000 ≤ D.c) (a : 2 ≤ d) (v : d ≤ 3)
    (r : D.r = Ratio d D.c D.x D.y D.s) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ),
      0 < t ∧ 1 ≤ beta D.c m t ∧ ∃ u ∈ Wall.Model.middle (32*D.c),
        DensityStep d m D.c t (atTilt m D.c (D.h m) t (Period.slope D) u) (zc D.x D.y) D.s.1 := by
  filter_upwards [eventually_ge_atTop 100000,center_large D,precision D hc] with m l b p _
  filter_upwards [p,cold m D.meet.cpos] with t f g
  exact ⟨g.1,g.2,drop_cutoff D hc a v r l b g.1 g.2 f⟩

end Z8
end HH
