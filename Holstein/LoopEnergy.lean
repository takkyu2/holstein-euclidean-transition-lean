module

public import Holstein.LoopTension
public import Holstein.LoopMass

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {u v : Chain d L ℤ} {p : Sites d L → ℤ} {q : Tile d L ℤ}
variable {F : Glow.Field d L} {B : ℝ}

def encodes (F : Glow.Field d L) (q : Tile d L ℤ) :=
  ∀ x i j, Glow.curl F x i j = Arc.step (q i j x)

theorem encodes_lift (u : Chain d L ℤ) : encodes (lift u) (C u) :=
  fun x i j => lift_curl u i j x

theorem flux_lower (h : d ≤ 3) (z : encodes F q) : (bulk q:ℝ) ≤ 9*‖F‖^2 := by
  have e (i j) : (∑ x, ((q i j x).natAbs:ℝ)) ≤ ‖F‖^2 := by
    have t (x) : 16*((q i j x).natAbs:ℝ) ≤ Glow.curl F x i j ^2 := by
      rw [z];exact instant _
    have a := (sum_le_sum (s:=univ) fun x _ => t x).trans (each_line F i j)
    rw [← mul_sum] at a
    linarith only [a]
  simp only [bulk,Nat.cast_sum]
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => e i j))).trans ?_
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_cast;nlinarith) (sq_nonneg _)

end Loop
end HH
