module

public import Holstein.DrumSpace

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

theorem Spaced.avoid (t : Spaced x y n) (a : Z8.sep z x ≤ 9*outer n) (b : 7*outer n ≤ Z8.sep z x) :
    z ∉ band n x y := by
  intro h
  cases n with
  | zero => simp [band,innerSites] at h
  | succ n =>
    have e := in_band.mp h
    have g := t.gap
    have := outer_one (n+1)
    have v := Loop.triangle x z y
    rw [Loop.reverse x z] at v;omega

theorem Spaced.free (t : Spaced x y n) : anchor n x ∉ band n x y := by
  cases n with
  | zero => simp [band,innerSites]
  | succ n =>
    have := t.large
    exact t.avoid ((anchor_near x _).trans (by omega)) ((anchor_far x n (by omega)).trans' (by omega))

theorem Spaced.valid (t : Spaced x y n) : basis (poles (band n x y)) :=
  proper (band_nodup ..) t.free

theorem Spaced.disjoint (t : Spaced x y (n+1)) (g : z ∈ Spread.block (outer (n+1))
    (anchor (n+1) x)) : z ∉ band (n+1) x y := by
  have d := Spread.block_near g
  have a := t.large
  have h := anchor_far x n (by omega)
  have w := anchor_near x (n+1)
  have u := Loop.triangle z (anchor (n+1) x) x
  have i := Loop.triangle (anchor (n+1) x) z x
  rw [Loop.reverse _ z] at i
  exact t.avoid (by omega) (by omega)

theorem Spaced.blind (t : Spaced x y n) (g : G ∈ layer (band n x y)) :
    inner ℝ (pitch n x y) G = 0 := by
  obtain ⟨f,rfl,d⟩ := layer_mem g
  rw [pitch_eval]
  cases n with
  | zero =>
    have h := funext (show ∀ z, f z = 0 from fun z => d z (by simp [band,innerSites]))
    simp [h,weigh]
  | succ n =>
    have e (z : Sites 2 L) (b : ∀ v ∈ Spread.block (outer (n+1)) (anchor (n+1) z), f v = 0) :
        weigh (readAt (n+1) z) f = 0 := by
      refine sum_eq_zero fun v _ => ?_
      unfold readAt Spread.pool
      split
      next p => rw [b _ p,mul_zero]
      rw [zero_mul]
    rw [e x (fun v h => d v (t.disjoint h)),e y (fun v h => d v (by
      simpa [in_band,or_comm] using t.flip.disjoint h)),sub_zero]

theorem band_support (b : 3 ≤ L) (n : ℕ) (x y : Sites 2 L) :
    layer (band n x y) ≤ spanOn (pairBox x y (4*outer n)) := by
  intro F h
  obtain ⟨u,rfl,w⟩ := layer_mem h
  rintro ⟨z,i⟩ h
  have j : 4*outer n < Z8.sep z x ∧ 4*outer n < Z8.sep z y := by
    simpa only [pair_in,not_or,not_le] using h
  have a : Z8.sep z x ≤ sep (z+Period.shift i) x+1 := (sep_step b z x i).2
  have u₀ : Z8.sep z y ≤ sep (z+Period.shift i) y+1 := (sep_step b z y i).2
  have q := outer_one n
  simp only [grad_eval,w z (fun g => by have := in_band_le g;omega),
    w (z+Period.shift i) (fun g => by have := in_band_le g;omega),sub_zero]

end Drum
end HH
