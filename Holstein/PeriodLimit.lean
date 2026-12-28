module

public import Holstein.PeriodGas

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d N L : ℕ} [NeZero N] [NeZero L]


open Wall Wall.Model Tri

theorem at_section (R : Run) [NeZero R.m] (d n : ℕ) (u : ℝ) :
    Z8.atSection d R.m R.D.c R.t (atU R u) n R.K =
      log (Z R d (n+3) u) / size (Sites d (n+3)) := by
  rw [Z8.atSection,Z,Period.clock]
  rfl

theorem from_diagrams {m : ℕ} [NeZero m] {t : ℝ} (D : Junction) (s : 2*m < N)
    (c : 1000000 ≤ D.c) (a : 2 ≤ d) (v : d ≤ 3)
    (r : D.r = Ratio d D.c D.x D.y D.s) (l : 100000 ≤ m)
    (ht : 0 < t) (hb : 1 ≤ Z8.beta D.c m t) (b : 1 ≤ D.h m)
    (q : ∀ (L : ℕ) [NeZero L], 3 ≤ L → 600 ≤ L →
      ∀ᶠ K in atTop, ∃ f : Gas.Activities d N L,
        Gas.Diagram D.c v (Gas.activities f) ∧ Realized ⟨D,m,K,t⟩ f) :
    ∃ u ∈ Wall.Model.middle (32*D.c),
      Z8.DensityStep d m D.c t (Z8.atTilt m D.c (D.h m) t (slope D) u) (zc D.x D.y) D.s.1 := by
  apply Z8.from_sections (N:=N) D.meet c a v l ht hb b
  intro n
  filter_upwards [q _ (Z8.phase_shape n).1 (Z8.phase_shape n).2] with K f₀
  obtain ⟨f,y,x⟩ := f₀
  let R : Run := ⟨D,m,K,t⟩
  have : NeZero R.m := inferInstanceAs (NeZero m)
  refine ⟨_,offsetW R N d,y.small,fun u p => ?_⟩
  exact (at_section R d (Z8.phaseIndex n) u).trans (balance R s r (Z8.phase_shape n).1 ht y x u p)

end Period
end HH
