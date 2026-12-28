module

public import Holstein.WideOrder
public import Holstein.PulseCycle

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] [NeZero N] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} [NeZero S.m] {v : ℝ}
open Bundle Join Replica Needle Product


def packet (S : Trial ρ₀) [NeZero S.m] (v : ℝ) (q : Roads d L → ℂ) (z : Sample d N L) : ℂ :=
  ((fee S v z.1 / Z S d L v:ℝ) : ℂ) * Net.token dust (mob (marks S z.1 v q)) z.2

def summed (S : Trial ρ₀) [NeZero S.m] (N : ℕ) [NeZero N] (v : ℝ) (q : Roads d L → ℂ) :=
  ∑ z : Sample d N L, packet S v q z

theorem at_zero (p : Panel d N L a S v) (z : Sample d N L) :
    packet S v 0 z = (p.marked.w z : ℂ) := by
  rcases z with ⟨x,A⟩
  have y (B) : marks S x v 0 B = ↑(Shard.real (streets _ _) S x v B) := by
    rw [marks,unchanged,real_eq];rfl
  have f (B) : mob (marks S x v 0) B = (localF S v x B : ℂ) := Fold.mob_real y B
  rw [weight]
  simp only [packet,Net.token,Net.ticket,Net.totalC,Net.partition,Complex.ofReal_mul,
    Complex.ofReal_sum,Net.amplify,Net.inflate,f,Complex.ofReal_div,Complex.ofReal_pow]

theorem unity (p : Panel d N L a S v) :
    summed (L:=L) (d:=d) S N v 0 = 1 := by
  simp only [summed,at_zero p,← Complex.ofReal_sum,Dist.total,Complex.ofReal_one]

theorem bound (p : Panel d N L a S v)
    (i j : Roads d L) (l : Bool) {s : ℂ} (r : ‖s‖ ≤ 1/4) (z : Sample d N L) :
    ‖packet S v (route s (Needle.probe i j l)) z‖ ≤ overhead S.D 4 * p.marked.w z := by
  rcases z with ⟨x,A⟩
  have f : 0 ≤ fee S v x / Z S d L v := div_nonneg (fee_pos _ _ _).1 (part_pos ..).le
  rw [packet,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg f]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (overhead_max i j S.D p.cold) (p.marked.nn _))
  rw [weight,mul_left_comm]
  obtain ⟨ε,u⟩ := p.sharp
  exact mul_le_mul_of_nonneg_left
    (controlled p.hi p.sizeL p.period S p.lo p.cold p.hop u x _ _ p.in_zone
      (small i j l r) _ (Needle.four i j) (here i j s l) A) f

end Sheet
end HH
