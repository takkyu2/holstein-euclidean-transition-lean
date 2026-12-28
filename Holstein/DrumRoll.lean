module

public import Holstein.DrumAll
public import Holstein.FlipSettle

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

theorem sum_batch (H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ)
    (n : ℕ) (x y : Sites 2 L) (F) :
    ∑ z, batch H n (x+z) (y+z) F = ∑ z, batch H 0 (x+z) (y+z) F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [batch,sample]
    rw [← mul_sum,sum_comm]
    have t (v : Shifts L (n+1)) :
        ∑ z, batch H n (x+z+v.val) (y+z+v.val) F = ∑ z, batch H 0 (x+z) (y+z) F := by
      rw [← ih]
      exact Fintype.sum_equiv (Equiv.addRight v.val) _ _ fun z => by simp [add_assoc]
    simp only [t,sum_const,card_univ,nsmul_eq_mul,batch]
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _

theorem Bundle.sum_loss (q : Bundle S H) (D : Glow.Field 2 L) (n : ℕ) (x y : Sites 2 L) (F) :
    ∑ z, dipLoss (batch (reset H D) n (x+z) (y+z)) F =
      ∑ z, dipLoss (batch (reset H D) 0 (x+z) (y+z)) F := by
  unfold dipLoss
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => (q.reset_cap _ _ _ _).loss_nn F),
    ← ENNReal.ofReal_sum_of_nonneg (fun z _ => (q.reset_cap _ _ _ _).loss_nn F),
    sum_sub_distrib,sum_sub_distrib,← Complex.re_sum,← Complex.re_sum,sum_batch]

omit [NeZero L] in
theorem total_test {ι : Type} [Fintype ι] {P : ι → Glow.Field 2 L → ℝ≥0∞}
    (c : Continuous U) (q : ∀ i, Continuous (P i)) (l : List (Glow.Field 2 L)) (F) :
    (∑ i, test l U (P i) F) = test l U (fun x => ∑ i, P i x) F := by
  simp only [Wave.test,sum_mul]
  exact (congrFun (over_sum (H:=fun i x => P i x*flux U x)
    l univ (fun i _ => plain_meas c (q i))) F).symm

theorem Bundle.sum_wall (q : Bundle S H) (c : Continuous U)
    (n : ℕ) (x y : Sites 2 L) :
    ∑ z, wall U H n (x+z) (y+z) = ∑ z, wall U H 0 (x+z) (y+z) := by
  unfold wall
  rw [← Flip.swap,← Flip.swap]
  refine tsum_congr fun ω => ?_
  rw [total_test c (fun z => dip_cont (q.reset_cap _ _ _ _).cont),
    total_test c (fun z => dip_cont (q.reset_cap _ _ _ _).cont)]
  simp only [q.sum_loss _ n]

theorem Layout.sum_factor (q : Layout p) (n : ℕ) (x y : Sites 2 L) :
    ∑ z, ENNReal.ofReal (factor p n (x+z) (y+z)) ≤
      ∑ _z : Sites 2 L, ENNReal.ofReal (1-slack n/4) := by
  have g (x : Sites 2 L) : mix (fun z => reserve p n (x+z)) ≤ slack n/2048 := by
    rw [mix,Fintype.sum_equiv (Equiv.addLeft x) (fun i => reserve p n (x+i)) (reserve p n) (fun _ => rfl)]
    exact q.total n
  have e : mix (fun z => factor p n (x+z) (y+z)) ≤ mix (fun _ : Sites 2 L => 1-slack n/4) := by
    unfold factor bill
    rw [mix_add,mix_fix,mix_fix,mix_mul,mix_add]
    linarith only [g x,g y,slack_pos n]
  have u (z : Sites 2 L) : 0 ≤ factor p n (x+z) (y+z) := by
    unfold factor
    linarith only [slack_small n,bill_nn p n (x+z) (y+z)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => u z),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by linarith only [slack_small n])]
  exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left e (by positivity))

theorem Scene.square (s : Scene p S k Q U) (q : Family S H)
    (a : Spaced x y n) (t : Z8.sep x y < reachRatio*outer (n+1)) :
    ∑ z, wall U H 0 (x+z) (y+z) ≤
      ∑ _z : Sites 2 L, ENNReal.ofReal (1-slack n/4)*vault U := by
  rw [← q.basic.sum_wall (s.ready (roots_proper x)).cont n,← sum_mul]
  refine le_trans (sum_le_sum fun z _ => s.all_sectors q (n:=n) ?_ ?_) ?_
  · unfold Spaced;rw [parallel];exact a
  · rw [parallel];exact t
  rw [← sum_mul];exact mul_le_mul_of_nonneg_right (s.layout.sum_factor ..) bot_le

end Drum
end HH
