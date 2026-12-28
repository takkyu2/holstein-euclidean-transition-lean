module

public import Holstein.DrumTowerStep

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

def Output (p : List (Token 2 L)) (U : Glow.Field 2 L → ℝ)
    (H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ)
    (z : Sites 2 L) (n : ℕ) (x y : Sites 2 L) :=
  Nearby (poles (roots z)) U (nodeAvg U H n x y) (Normal n x y)
    (slack n) (reserve p n x + reserve p n y)

theorem Scene.advance (s : Scene p S k Q U) (q : Bundle S H)
    (a : Spaced x y (n+1)) (f₀ : z ∉ band (n+1) x y)
    (c : Clear p (n+1) x) (d : Clear p (n+1) y)
    (ih : ∀ u : Shifts L (n+1), Output p U H z n (x+u.val) (y+u.val)) :
    Output p U H z (n+1) x y := by
  unfold Output Nearby at ih
  choose h m j b w v using ih
  let I (u : Shifts L (n+1)) := Drum.rotate U n x y u (h u)
  have i (u) : Normal (n+1) x y (I u) := s.rotate a c d (j u)
  have r := s.ready (roots_proper z)
  have e := s.ready a.valid
  have l := s.node_normal q a c d
  obtain ⟨o,t⟩ := last_sites f₀ (band_nodup ..)
  have y₀ (u : Shifts L (n+1)) :
      RMS (law (poles (roots z)) U 0) (fun G => I u G - m u) (8/100*m u) := by
    obtain ⟨_,b₁,h₁⟩ := s.elastic
    have g := a.large
    exact propagate s.stable h₁ b₁ (along_joint _ _) a.valid (along_joint _ _)
      (roots_proper z) s.even t (s.stiff.shift (by omega) x y u)
      ((a.clearance u).deflect (j u).localize _) (j u).cap (w u)
  have g := add_nonneg (reserve_nn p (n+1) x) (reserve_nn p (n+1) y)
  have step : slack (n+1) = slack n/2 := by
    rw [slack,unit_next,slack];have := unit_pos n;field_simp;ring
  unfold Output
  rw [step]
  refine next_envelope r s.even (Normal _ _ _) (slack_pos _).le g l.cap l.sym l
    (s.next q a) (fun u => (i u).cap) (fun u => (i u).sym) (normal_sample i)
    b y₀ (cost:=fun u => reserve p n (x+u.val) + reserve p n (y+u.val))
    (fun u => rms_shift r e (s.node_cap q (a.down u.val)) (j u).cap t (v u) _) ?_
  rw [mix_add]
  exact (add_le_add (s.layout.next n x) (s.layout.next n y)).trans_eq (by ring)

theorem Scene.induct (s : Scene p S k Q U) (q : Bundle S H)
    (a : Spaced x y n) (g : z ∉ band n x y) : Output p U H z n x y := by
  induction n using Nat.strong_induction_on generalizing x y
  rename_i n ih
  have r := s.ready (roots_proper z)
  by_cases t : 2 ≤ reserve p n x + reserve p n y
  · exact nearby_large r (s.node_cap q a) (Normal _ _ _) (normal_one ..) (slack_small n) t
  have c := s.layout.clear (x:=x) (n:=n) (by linarith only [t,reserve_nn p n y])
  have d := s.layout.clear (x:=y) (n:=n) (by linarith only [t,reserve_nn p n x])
  cases n with
  | zero =>
    unfold Output
    rw [s.zero q,s.pack.free c d (q x y)]
    refine ⟨fun _ => 1,1,normal_one ..,slack_small _,
      ⟨by norm_num,by simp [r.const],?_⟩,rms_zero _ _ _ (add_nonneg (reserve_nn ..) (reserve_nn ..))⟩
    simp only [Complex.ofReal_one]
    exact rms_zero _ _ (fun _ => 1) (by norm_num)
  | succ n =>
    refine s.advance q a g c d fun u => ?_
    exact ih n (Nat.lt_succ_self _) (a.down u.val) (fun h => g (band_sub _ _ u h))

end Drum
end HH
