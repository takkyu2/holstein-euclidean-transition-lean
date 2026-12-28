module

public import Holstein.DrumSum

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Period Z8 Glow Globe
variable {L r R n m : ℕ} [NeZero L] {a x y z v w : Sites 2 L} {i : Fin 2}
    {A B : Finset (Roads 2 L)} {F G D : Glow.Field 2 L} {f g : Sites 2 L → ℝ}
    {l j o : List (Sites 2 L)} {X Y : Finset (Sites 2 L)}
    {U V : Glow.Field 2 L → ℝ} {h : Glow.Field 2 L → ℂ} {k t s : ℝ}
open Grove
variable {p : List (Token 2 L)} {b : ℕ} {α γ : Token 2 L} {S : Finset (Finset (Roads 2 L))}
open Wave
variable {Q : Glow.Field 2 L → ℝ} {H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ}

variable {ω : Fin 2 → ℤ} {d m₀ : ℝ}

def vault (U : Glow.Field 2 L → ℝ) :=
  ∑' ω : Fin 2 → ℤ, test (axes 2 L) U 1 (seam L ω)

def wall (U : Glow.Field 2 L → ℝ) (H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ)
    (n : ℕ) (x y : Sites 2 L) :=
  ∑' ω : Fin 2 → ℤ, test (axes 2 L) U
    (dipLoss (batch (reset H (seam L ω)) n x y)) (seam L ω)

def factor (p : List (Token 2 L)) (n : ℕ) (x y : Sites 2 L) :=
  1-slack n/2+2*bill p n x y

omit [NeZero L] in
theorem dip_cont (q : Continuous h) : Continuous (dipLoss h) :=
  ENNReal.continuous_ofReal.comp (continuous_const.sub (Complex.continuous_re.comp q))

theorem relabel {P : Glow.Field 2 L → ℝ≥0∞} (p : Ready (poles (roots z)) U)
    (q : Continuous P) :
    test (axes 2 L) U P = test (poles (roots z)) U P := root_free _ _ (plain_meas p.cont q)

omit [NeZero L] in
theorem ones {l : List (Glow.Field 2 L)} (p : Ready l U) (F) :
    test l U 1 F = ENNReal.ofReal (normZ l U F) := by
  rw [test_const,over_flux p.good];rfl

theorem Scene.all_sectors (s : Scene p S k Q U) (q : Family S H) (a : Spaced x y n)
    (t : Z8.sep x y < reachRatio*outer (n+1)) :
    wall U H n x y ≤ ENNReal.ofReal (factor p n x y)*vault U := by
  obtain ⟨M,e,v,u⟩ := s.tip q.basic a a.free t
  have r := s.ready (roots_proper (anchor n x))
  have b := bill_nn p n x y
  have c := q.basic.cap n x y
  have z := (normZ_pos (poles (roots (anchor n x))) U 0).le
  refine leak_join L _ _ (B:=ENNReal.ofReal (normZ (poles (roots (anchor n x))) U 0 *
    (2*M+bill p n x y))) ?_ ?_
  · rw [seam_zero,reset_zero,relabel r (dip_cont c.cont), r.loss_eq c,amp,
      Complex.re_ofReal_mul,relabel r (P:=1) continuous_const,ones r]
    exact budget n b e z v ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (c.norm r 0)))
  intro ω h
  have w := q.basic.reset_cap (seam L ω) n x y
  have l := s.sector_all q a a.free e u ω
  rw [relabel r (dip_cont w.cont),r.loss_eq w,relabel r (P:=1) continuous_const,ones r,
    leakage,ite_eq_right h]
  exact budget_tail n b e z (normZ_pos ..).le (exp_pos _).le (s.smaller _ _)
    ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans l))

end Drum
end HH
