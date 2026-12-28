module

public import Holstein.SheetInk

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


theorem width (D : Book ρ₀) : 3/4 ≤ wc D.x D.y := by
  cases ρ₀ <;> exact D.meet.gap

theorem charged {i j : Sites d L} (e : i ≠ j) :
    Z8.charged S.m S.t S.time (Z8.field S.m S.t (atU S v)) i j S.K =
      wc S.D.x S.D.y ^ 2 * p.law.avg (fun z => ink (z i).1 * ink (z j).1) := by
  rw [← Dist.scale,readout p (fun c => wc S.D.x S.D.y ^ 2 * (ink (c i) * ink (c j)))]
  exact congrArg (Z8.sampleAt _ _ _ _ _ _ _) (funext fun x => by
    rw [← Sheet.average (ρ₀:=ρ₀) (width S.D) x e,blend,blend,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..)

def Confident (P : Wall.Dist (Config d N L)) :=
  ∀ i j, P.prob (fun z => (z i).1 = .sc ∨ (z i).1 ≠ (z j).1) ≤ 1/100

theorem firm (z : Confident p.law) {i j : Sites d L} (e : i ≠ j) :
    1/2 ≤ Z8.charged S.m S.t S.time (Z8.field S.m S.t (atU S v)) i j S.K := by
  rw [charged p e]
  have y := common_mean (wc S.D.x S.D.y) p.law i j
  simp only [commonValue,ite_eq_right e,Dist.scale] at y
  refine le_trans ?_ y
  have g := width S.D
  refine le_trans (b:=(3/4:ℝ)^2*(1-2*(1/100))) (by norm_num) ?_
  exact mul_le_mul (by gcongr) (by linarith [z i j]) (by norm_num) (sq_nonneg _)

theorem diagonal {m K : ℕ} [NeZero m] (t β μ : ℝ) (i j : Z8.Box d L) :
    Z8.charged m t β μ i j K - 1/4 ≤ Z8.charged m t β μ i i K := by
  let A := HH.ham K (Z8.wire d m L) t μ
  have b : Macro.part A β = ∑ x, kernel A β x x := (kernel_trace (ham_sym ..) β).symm
  unfold Z8.charged Z8.sampleAt
  dsimp only
  rw [sub_le_iff_le_add,div_le_iff₀ (part_pos ..),add_mul,div_mul_cancel₀ _ (part_pos ..).ne',
    b,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Z8.nonnegative_kernel (ham_sym ..) _ _)
  have j' : |Z8.staggerCell x j| ≤ 1 := stagger_box _
  have y := abs_le.mp j'
  rw [Z8.chargeProduct,Z8.chargeProduct]
  nlinarith [sq_nonneg (Z8.staggerCell x i - Z8.staggerCell x j/2)]

end Sheet
end HH
