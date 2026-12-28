module

public import Holstein.DrumInduct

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

theorem recover (H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ)
    (n : ℕ) (x y : Sites 2 L) (F) :
    signal (pitch n x y) F * unhook H n x y F = batch H n x y F := by
  rw [unhook,join_signal,neg_add_cancel];simp [signal]

theorem Scene.pole (s : Scene p S k Q U) (q : Bundle S H) (a : Spaced x y n) :
    avg (poles (band n x y)) U (batch H n x y) =
      fun F => signal (pitch n x y) F * nodeAvg U H n x y F := by
  have j := funext (pull (s.ready a.valid) (D:=pitch n x y) (fun _ t => a.blind t)
    (q.unhook_cap n x y).cont)
  simp only [recover] at j
  exact j

def bill (p : List (Token 2 L)) (n : ℕ) (x y : Sites 2 L) :=
  reserve p n x + reserve p n y

theorem bill_nn (p : List (Token 2 L)) (n : ℕ) (x y : Sites 2 L) :
    0 ≤ bill p n x y := add_nonneg (reserve_nn ..) (reserve_nn ..)

theorem Scene.tip (s : Scene p S k Q U) (q : Bundle S H) (a : Spaced x y n)
    (g : z ∉ band n x y) (t : Z8.sep x y < reachRatio*outer (n+1)) :
    ∃ m : ℝ, slack n ≤ m ∧
      9/10*m - bill p n x y ≤ (avg (poles (roots z)) U (batch H n x y) 0).re ∧
      RMS (law (poles (roots z)) U 0) (avg (poles (band n x y)) U (batch H n x y))
        (11/10*m + bill p n x y) := by
  obtain ⟨h,m,i,d,u,w⟩ := s.induct q a g
  obtain ⟨o,e⟩ := last_sites g (band_nodup ..)
  have r := s.ready (roots_proper z)
  let D := pitch n x y
  have c := s.node_cap q a
  have j := u.finish s.stable (along_joint _ _) (roots_proper z) s.even r (s.stiff.last t) i.cap
  have l := (signal_cap D).trivial r 0
  have l' := l.prod w
  simp only [mul_sub,integral_sub ((c.twist D).int r 0) ((i.cap.twist D).int r 0),
    one_mul] at l'
  have k₀ := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans l')
  rw [Complex.sub_re] at k₀
  have y₁ := (u.norm r).add w
  simp only [add_sub_cancel] at y₁
  refine ⟨m,d,?_,?_⟩
  · rw [← tower r (s.ready a.valid) e (q.cap n x y) 0,s.pole q a]
    unfold avg bill
    unfold avg at j
    unfold D at k₀
    linarith only [k₀,j]
  rw [s.pole q a]
  refine (c.twist D).rms r 0 y₁.nn ?_
  simp only [norm_mul,D,signal,spin_norm,one_mul]
  exact y₁.le

end Drum
end HH
