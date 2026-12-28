module

public import Holstein.DrumGauge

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

theorem shift_avg {g : Glow.Field 2 L → ℂ} {c : ℂ}
    (t : ∀ e ∈ A, F e = 0) (e : Separates A U) (b : layer j ≤ spanOn A)
    (p : Ready (poles j) U) (u : Continuous h) (v : Continuous g)
    (q : ∀ w, g (w+F) = c*h w) (x : Glow.Field 2 L) :
    avg (poles j) U g (F+x) = c * avg (poles j) U h x := by
  have w (z : Glow.Field 2 L) (r : z ∈ space (poles j)) :
      U (x+F+z) = (U (x+F)-U x)+U (x+z) := by
    have i := e x F (off_iff.mpr t) z (b r)
    unfold rect at i;linarith only [i]
  have a := reduce_delta p.good p.good w
  rw [add_comm F,p.expand v,p.expand u,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [support (poles j)] with z r
  rw [pdf,pdf,a,w z r,add_sub_add_left_eq_sub,add_right_comm x F z,q,Complex.real_smul,Complex.real_smul,mul_left_comm]

theorem Scene.gauge (s : Scene p S k Q U) (q : Family S H) (a : Spaced x y (n+1))
    (u : Clear p (n+1) x) (w : Clear p (n+1) y)
    (e : seam L ω = F + grad f)
    (b : ∀ i ∈ pairBox x y (16*outer (n+1)), F i = 0) (G) :
    avg (poles (band (n+1) x y)) U (batch (reset H (seam L ω)) (n+1) x y) (F+G) =
    spin (f y-f x) * avg (poles (band (n+1) x y)) U (batch H (n+1) x y) G := by
  have d := within S (pairBox x y (4*outer (n+1)))
  have l := (band_support s.large _ _ _).trans (span_in d)
  have i := s.tree.clean (pairBox x y (4*outer (n+1)))
  have h := (s.pack.sub (r:=4*outer (n+1)) u w (by omega)).trans
    (pair_up _ _ (R:=16*outer (n+1)) (by omega))
  have t := fun e g => b e (h g)
  refine shift_avg t (s.sep _ i) l (s.ready a.valid) (q.basic.cap ..).cont
    (q.basic.reset_cap ..).cont (batch_reset fun v j z => ?_) G
  have c : points (x+v) (y+v) ⊆ pairBox x y (4*outer (n+1)) := by
    intro e g
    simp only [points,mem_insert,mem_singleton] at g
    rcases g with rfl|rfl
    · exact pair_in.mpr (Or.inl (by rw [offset];omega))
    exact pair_in.mpr (Or.inr (by rw [offset];omega))
  have m := a.large
  have r := spin_stays (r:=16*outer (n+1)) (z:=x) (x:=x+v) (by omega) e
    (fun e p => b e (mem_union_left _ p)) (by rw [offset];omega)
  have r' := spin_stays (r:=16*outer (n+1)) (z:=y) (x:=y+v) (by omega) e
    (fun e p => b e (mem_union_right _ p)) (by rw [offset];omega)
  simp only [batch,reset]
  rw [(q _ _).support _ i (c.trans d) _ t,← mul_assoc,← signal_add,
    e,show z+F+ -(F+grad f)=z+ -grad f by abel,signal_add]
  simp only [signal,inner_neg_right,pitch_zero,neg_sub,spin_sub,r,r']
  ring

end Drum
end HH
