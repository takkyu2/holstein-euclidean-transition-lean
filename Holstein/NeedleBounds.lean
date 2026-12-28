module

public import Holstein.NeedleCross

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Needle

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard

open Period Tri Wall Web
variable {d N L : ℕ} [NeZero L] (S : Trial ρ₀) {w : ℝ} (v : ℝ) {b : d ≤ 3}
    {A : Finset (Sites d L)} {x : Config d N L} {q r : Roads d L → ℂ}
    {φ : Sites d L → Bool}
variable (P : ℝ)


variable (i j : Roads d L) {s : ℂ}

def ends : Finset (Sites d L) :=
  {(streets d L i).1,(streets d L i).2,(streets d L j).1,(streets d L j).2}

theorem four : (ends i j).card ≤ 4 := by
  unfold ends
  exact le_trans (card_insert_le ..) (Nat.succ_le_succ (le_trans (card_insert_le ..)
    (Nat.succ_le_succ (le_trans (card_insert_le ..) (by simp)))))

theorem here (s : ℂ) (l : Bool) : near (route s (probe i j l)) (ends i j) := by
  intro k h
  by_cases r : k = i
  · simp [r,ends]
  by_cases y : k = j
  · simp [y,ends]
  simp [route,probe,dot,r,y] at h

omit [NeZero L] in
theorem small (l : Bool) (r : ‖s‖ ≤ 1/4) (k) : ‖route s (probe i j l) k‖ ≤ 1/2 := by
  have d (p) : |dot p k| ≤ 1 := by unfold dot;split <;> norm_num
  have e : |probe i j l k| ≤ 2 := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,show |sign l| = 1 by cases l <;> simp [sign],one_mul]
    linarith [d i,d j]
  rw [route,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul r e (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem overhead_max (D : Book ρ₀) (c : 1000000 ≤ D.c) :
    overhead D (ends i j).card ≤ overhead D 4 := by
  have k : 1 ≤ 2*Shard.background D / Fold.margin D.c := by
    rw [le_div_iff₀ (Fold.margin_pos c)]
    have y := Fold.margin_le c
    have := bg_ge D
    unfold Net.dilute at y
    linarith
  have a : cost D (ends i j).card ≤ cost D 4 := pow_le_pow_right₀ k (four ..)
  refine (pow_le_pow_left₀ (by have := cost_nn D c (ends i j).card; positivity)
    (show 2*(1+cost D (ends i j).card) ≤ 2*(1+cost D 4) by linarith) _).trans ?_
  exact pow_le_pow_right₀ (by linarith [cost_nn D c 4]) (four ..)

end Needle
end HH
