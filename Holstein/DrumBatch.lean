module

public import Holstein.DrumBundle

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

omit [NeZero L] in
theorem join_signal (D F G : Glow.Field 2 L) (z : ℂ) :
    signal D G * (signal F G*z) = signal (F+D) G*z := by
  rw [signal_pair];ring

theorem unhook_zero (H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ) (x y : Sites 2 L) :
    unhook H 0 x y = H x y := by
  funext G
  simp only [unhook,batch,join_signal,add_neg_cancel]
  simp [signal]

theorem batch_quiet
    (a : ∀ v, sep v 0 ≤ 2*outer n → Quiet A
      (fun G => signal D G*batch H 0 (x+v) (y+v) G)) :
    Quiet A (fun G => signal D G*batch H n x y G) := by
  induction n generalizing x y with
  | zero => simpa only [add_zero] using a 0 (by rw [sep_self];omega)
  | succ n ih =>
    simp only [batch,sample_mul]
    refine sample_quiet fun i => ih fun w v => ?_
    have t := Loop.triangle (i.val+w) i.val 0
    rw [offset] at t
    have e := Loop.in_cube.mp i.property
    have := outer_gap n
    simpa only [add_assoc] using a (i.val+w) (by omega)

theorem Scene.batch_local (s : Scene p S k Q U) (q : Bundle S H) (t : Spaced x y (n+1))
    (u : Clear p (n+1) x) (w : Clear p (n+1) y) :
    Quiet (pairBox x y (12*outer (n+1))) (unhook H (n+1) x y) := by
  refine batch_quiet fun v g => ?_
  simp only [batch,join_signal,← sub_eq_add_neg]
  have a := outer_one (n+1)
  have b := t.large
  have d : outer 0 = 1 := by simp [outer]
  exact (pitch_diff (by omega) (by omega) (by omega) x y).mul (s.local_input u w g (q _ _))

theorem Bundle.unhook_cap (q : Bundle S H) (n : ℕ) (x y : Sites 2 L) :
    Cap (unhook H n x y) 1 := (q.cap n x y).twist _

theorem Scene.node_cap (s : Scene p S k Q U) (q : Bundle S H) (t : Spaced x y n) :
    Cap (nodeAvg U H n x y) 1 := (q.unhook_cap ..).after (s.ready t.valid)

theorem Scene.node_normal (s : Scene p S k Q U) (q : Bundle S H) (t : Spaced x y (n+1))
    (u : Clear p (n+1) x) (w : Clear p (n+1) y) : Normal (n+1) x y (nodeAvg U H (n+1) x y) :=
  s.localize t u w (q.unhook_cap ..) ((mirror_signal _).mul (q.mirror _ _ _)) (s.batch_local q t u w)

end Drum
end HH
