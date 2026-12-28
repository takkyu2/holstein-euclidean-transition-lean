module

public import Holstein.SheetLocal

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


theorem ext_w {X : Type} [Fintype X] {P Q : Wall.Dist X} (h : ∀ x, P.w x = Q.w x) : P = Q := by
  cases P;cases Q
  congr 1
  exact funext h

theorem allowed (d N L : ℕ) [NeZero N] (o : Option Bool) :
    ∃ x : Config d N L, keep o x :=
  ⟨fun _ => (.cp,false,0),fun _ => .inr (by decide : Color.cp ≠ Color.sc)⟩

theorem Panel.mem (p : Panel d N L a S v) (x : Config d N L) (h : 0 < p.law.w x) : keep ρ₀ x := by
  apply (fee_pos S v x).2.mp
  exact pos_of_mul_pos_left ((div_pos_iff_of_pos_right (part_pos ..)).mp h)
    ((grid p.hi L).healthy (p.light x) _).1.le

theorem gibbs (W : Config d N L → ℝ) (B : ℝ)
    (q : ∀ x, keep ρ₀ x → fee S v x = exp (B + W x - ∑ i, p.logF (shiftSite i x))) :
    p.law = boltz W (keep ρ₀) (allowed d N L ρ₀) := by
  have h (x : Config d N L) :
      fee S v x * Net.partition (localF S v x) univ = exp B * Wall.share W (keep ρ₀) x := by
    rw [Wall.share]
    split
    · next l =>
      rw [q x l,p.log_sum,exp_sub,exp_add,
        exp_log ((grid p.hi L).healthy (p.light x) _).1,
        div_mul_cancel₀ _ ((grid p.hi L).healthy (p.light x) _).1.ne']
    next l =>
      have t := fee_pos S v x
      rw [le_antisymm (not_lt.mp (mt t.2.mp l)) t.1,zero_mul,mul_zero]
  have z := total p
  simp_rw [h,← Finset.mul_sum] at z
  apply ext_w
  intro x
  change _ * _ / Period.Z S d L v = Wall.share W _ x / normZ W _
  rw [h,← z,mul_div_mul_left _ _ (exp_pos _).ne']
  rfl

end Sheet
end HH
