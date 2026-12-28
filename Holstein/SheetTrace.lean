module

public import Holstein.SheetData

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Wall.Model Tri Gas Web

variable {d N L : ℕ} [NeZero L] [NeZero N] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} [NeZero S.m] {v : ℝ}
variable (p : Panel d N L a S v)


omit [NeZero S.m] in
theorem fee_pos (S : Trial ρ₀) (v : ℝ) (x : Config d N L) :
    0 ≤ fee S v x ∧ (0 < fee S v x ↔ keep ρ₀ x) := by
  have f (a : Color) := chip_pos S (v / slope S.D) N (NeZero.pos N) a
  refine ⟨mul_nonneg (prod_nonneg fun i _ => (f _).1) (exp_pos _).le,?_⟩
  rw [fee,mul_pos_iff_of_pos_right (exp_pos _)]
  constructor
  · intro y i
    apply (f _).2.mp
    apply lt_of_le_of_ne (f _).1
    intro e
    exact y.ne' (prod_eq_zero (mem_univ i) e.symm)
  intro y
  exact prod_pos fun i _ => (f _).2.mpr (y i)

include p

omit [NeZero N] [NeZero S.m] in
theorem trace_eq (x : Config d N L) :
    (tray S (v/slope S.D) x:ℂ) * fullWeight S v x =
      ((fee S v x * Net.partition (localF S v x) univ : ℝ):ℂ) := by
  rw [Shard.realized S p.lo v p.in_zone x,fee,mul_assoc,Complex.ofReal_mul]
  simp only [localF,Net.partition,activities,recover,Complex.ofReal_mul]

theorem total :
    ∑ x : Config d N L, fee S v x * Net.partition (localF S v x) univ = Z S d L v := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,weigh S p.sizeN p.hop p.sizeL]
  exact sum_congr rfl fun _ _ => (trace_eq p _).symm

def Panel.law (p : Panel d N L a S v) : Wall.Dist (Config d N L) where
  w x := fee S v x * Net.partition (localF S v x) univ / Z S d L v
  nn x := div_nonneg (mul_nonneg (fee_pos _ _ _).1
    ((grid p.hi L).healthy (p.light x) _).1.le) (part_pos ..).le
  total := by rw [← Finset.sum_div,Sheet.total p,div_self (show Z S d L v ≠ 0 from (part_pos ..).ne')]

theorem share (x : Config d N L) :
    (tray S (v/slope S.D) x:ℂ) * fullWeight S v x = ((Z S d L v * p.law.w x:ℝ):ℂ) := by
  rw [trace_eq p,Panel.law]
  dsimp only
  rw [mul_div_cancel₀ _ (show Z S d L v ≠ 0 from (part_pos ..).ne')]

end Sheet
end HH
