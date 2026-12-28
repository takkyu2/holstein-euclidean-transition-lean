module

public import Holstein.SheetOdd
public import Holstein.AxialWindow
public import Holstein.PairWindow

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] [NeZero N] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} [NeZero S.m] {v : ℝ}
variable (p : Panel d N L a S v)


open Z8

theorem damp (i j : Sites d L) : exp (sep j j - (sep i j:ℝ)) ≤ exp (-(sep i j:ℝ)/4) := by
  rw [sep_self,Nat.cast_zero,exp_le_exp]
  linarith [Nat.cast_nonneg (α:=ℝ) (sep i j)]

theorem low (p : Panel d N L false S v) (i j : Sites d L) :
    |paired S.m S.t S.time (field S.m S.t (atU S v)) i j S.K| ≤ exp (-(sep i j:ℝ)/4) := by
  by_cases e : i = j
  · subst j
    rw [sep_self,Nat.cast_zero,neg_zero,zero_div,exp_zero]
    exact paired_norm ..
  rw [bare p e,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have q : quantum S.D.s.2 ^ 2 ≤ 1 := by
    have g : 0 ≤ S.D.s.2 := by linarith [S.D.latitude]
    have h := mul_le_mul (exp_le_one_iff.mpr (by norm_num : (-2:ℝ) ≤ 0)) p.view.limit.2 g zero_le_one
    unfold quantum
    exact pow_le_one₀ (by positivity) (by linarith)
  refine (mul_le_of_le_one_left (abs_nonneg _) q).trans (le_trans ?_ (damp i j))
  refine Sheet.odd p (slow_sep p.sizeL j) i j (fun x y => cos (Tri.gap y x))
    (fun _ _ => abs_cos_le_one _) ?_
  intro x y
  rw [mirror,ite_eq_right (by norm_num [Macro.turn])]
  exact half_angle y x

theorem high (p : Panel d N L true S v) {i j : Sites d L} (e : i ≠ j) :
    |Z8.charged S.m S.t S.time (field S.m S.t (atU S v)) i j S.K| ≤ exp (-(sep i j:ℝ)/4) := by
  rw [Sheet.charged p e,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have q := pow_le_one₀ (show 0 ≤ wc S.D.x S.D.y by linarith [width S.D]) p.view.limit.1 (n:=2)
  refine (mul_le_of_le_one_left (abs_nonneg _) q).trans (le_trans ?_ (damp i j))
  refine Sheet.odd p (slow_sep p.sizeL j) i j (fun x y => ink x.1 * ink y.1) ?_ ?_
  · intro x y;cases x.1 <;> cases y.1 <;> norm_num [ink]
  intro x y
  rw [mirror,ite_eq_left (by norm_num [Macro.turn])]
  cases h : y.1 <;> simp [ink,Tri.flip,h,Tri.swap]

end Sheet
end HH
