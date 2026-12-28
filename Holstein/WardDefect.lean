module

public import Holstein.WardRamp
public import Holstein.WardShell

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Ward

open Word Matrix Product Heat Flow Macro Transport Gauge

open Period Z8
variable {d L : ℕ} [NeZero L] (h : 4 ≤ L)
    (F : Roads d L → ℝ) (x : Sites d L) (j : Roads d L) (u : ℝ)


def Flat (F : Roads d L → ℝ) (u : ℝ) : Prop :=
  0 ≤ u ∧ (∀ e, |F e| ≤ 1) ∧
    ∀ x y a, |F (y,a) - F (x,a)| ≤ u * sep x y

def toll (L : ℕ) := 4 * exp (-(L:ℝ)/32)

include h in
theorem defect (p : Flat F u) :
    |F j - diff (potential F x) j| * exp (-(sep x j.1:ℝ)/4) ≤
      (u+toll L) * radiusCost (sep x j.1) := by
  let r := sep x j.1
  have a : |F j - F (x,j.2)| ≤ u * r := p.2.2 _ _ _
  have e : exp (-(r:ℝ)/4) ≤ exp (-(r:ℝ)/8) :=
    exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) r])
  have b := mul_le_mul a e (exp_pos _).le (by have := p.1; positivity)
  rw [one_axis,add_mul,radiusCost,← mul_assoc u]
  have k := kink h ((x j.2 - j.1 j.2)-1)
  rw [sub_add_cancel] at k
  rcases k with k|⟨k,g⟩
  · rw [k,mul_one]
    exact b.trans (le_add_of_nonneg_right (by unfold toll; positivity))
  have s : (L:ℝ) ≤ 4 * r := by
    exact_mod_cast g.trans (Nat.mul_le_mul_left 4 (Finset.le_sup
      (f:=fun i => wrap (x i - j.1 i)) (mem_univ j.2)))
  rw [k,mul_sub,mul_one,show F j - (F (x,j.2)-F (x,j.2)*L) = F j-F (x,j.2) + F (x,j.2)*L by ring]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_add_le ..) (exp_pos _).le) ?_
  rw [add_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) L)]
  refine add_le_add b ?_
  calc
    _ ≤ 1 * (4*r) * exp (-(L:ℝ)/32 + -(r:ℝ)/8) := by
      have y := p.2.1 (x,j.2)
      gcongr
      linarith
    _ = _ := by rw [exp_add]; unfold toll; dsimp [r];ring

end Ward
end HH
