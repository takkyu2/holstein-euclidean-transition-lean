module

public import Holstein.DrumBatch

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

theorem pull (r : Ready (poles l) U) (e : ∀ F ∈ layer l, inner ℝ D F = 0)
    (c : Continuous h) (G) :
    avg (poles l) U (fun y => signal D y*h y) G = signal D G*avg (poles l) U h G := by
  have i : avg (poles l) U (fun y => signal D y*h y) G =
      avg (poles l) U (fun y => signal D G*h y) G := by
    refine r.local_eq ((signal_cap _).cont.mul c) (continuous_const.mul c) fun F p => ?_
    rw [signal_add,signal,signal,e F p,spin_zero,mul_one]
  rw [i,avg,integral_const_mul];rfl

theorem child_in (u : Shifts L (n+1)) :
    layer (band n (x+u.val) (y+u.val)) ≤ layer (band (n+1) x y) := by
  intro F h
  obtain ⟨f,rfl,e⟩ := layer_mem h
  exact layer_in fun w t => e w fun i => t (band_sub _ _ u i)

theorem Scene.step (s : Scene p S k Q U) (q : Bundle S H) (a : Spaced x y (n+1))
    (u : Shifts L (n+1)) :
    Drum.rotate U n x y u (nodeAvg U H n (x+u.val) (y+u.val)) =
    avg (poles (band (n+1) x y)) U (fun G =>
      signal (-(pitch (n+1) x y)) G * batch H n (x+u.val) (y+u.val) G) := by
  let C := pitch n (x+u.val) (y+u.val)
  let P := pitch (n+1) x y
  have c := q.unhook_cap n (x+u.val) (y+u.val)
  have b := a.down u.val
  have h (F : Glow.Field 2 L) (i : F ∈ layer (band n (x+u.val) (y+u.val))) :
      inner ℝ (C-P) F = 0 := by
    rw [inner_sub_left,b.blind i,a.blind (child_in u i),sub_self]
  obtain ⟨o,t⟩ := sub_perm (band_nodup ..) (band_nodup ..) (band_sub x y u)
  have r := s.ready b.valid
  have j := funext (pull r h c.cont)
  unfold Drum.rotate nodeAvg
  rw [← j,funext (tower (s.ready a.valid) r t (c.twist _))]
  congr 1
  funext F
  rw [unhook,join_signal]
  have e : -C + (C-P) = -P := by abel
  rw [e]

theorem Scene.next (s : Scene p S k Q U) (q : Bundle S H) (a : Spaced x y (n+1)) :
    nodeAvg U H (n+1) x y = sample (fun u : Shifts L (n+1) =>
      Drum.rotate U n x y u (nodeAvg U H n (x+u.val) (y+u.val))) := by
  have t : unhook H (n+1) x y = sample (fun u : Shifts L (n+1) =>
      fun G => signal (-(pitch (n+1) x y)) G * batch H n (x+u.val) (y+u.val) G) := by
    funext G
    rw [unhook,batch,sample_mul]
  rw [nodeAvg,t,sample_avg (s.ready a.valid) (fun _ => (q.cap ..).twist _)]
  simp only [s.step q a]

theorem Scene.zero (s : Scene p S k Q U) (q : Bundle S H) (x y : Sites 2 L) :
    nodeAvg U H 0 x y = H x y := by
  have b : band 0 x y = [] := by simp [band,innerSites]
  have r := s.ready (Spaced.valid (x:=x) (y:=y) (n:=0) (Or.inl rfl))
  funext F
  rw [nodeAvg,unhook_zero]
  exact (r.local_eq (q x y).cap.cont (continuous_const (y:=H x y F)) (x:=F)
    (fun z h => by simp [b,poles,space] at h;rw [h,add_zero])).trans (r.const _ _)

end Drum
end HH
