module

public import Holstein.SheetControl

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] [NeZero N] {v : ℝ}
    {S : Trial (some false)} [NeZero S.m]
    (p : Panel d N L false S v)


open Wall.Model

def costI (D : Book (some false)) := 4*D.c*Δ*(wc D.x D.y)^2
def energyI (D : Book (some false)) (i j : Tri.Spin N) :=
  if i.1 = j.1 then (0:ℝ) else costI D

theorem priceI (D : Book (some false)) : D.c ≤ costI D := by
  have y : 1 ≤ 4*Δ*wc D.x D.y ^ 2 := by
    have a : (3/4:ℝ)^2 ≤ wc D.x D.y ^ 2 := pow_le_pow_left₀ (by norm_num) (width D) _
    nlinarith [mul_le_mul_of_nonneg_right (show 7 ≤ Δ from Cell.delta_mem.1) (sq_nonneg (wc D.x D.y))]
  unfold costI
  nlinarith [mul_le_mul_of_nonneg_left y D.positive.le]

omit [NeZero N] [NeZero L] [NeZero S.m] in
theorem ceilingI (p : Panel d N L false S v) : costI S.D ≤ 32*S.D.c := by
  have y := p.view.limit.1
  have q : wc S.D.x S.D.y ^ 2 ≤ 1 := by nlinarith [width S.D]
  have g := mul_le_mul_of_nonneg_right (show Δ ≤ 8 from Cell.delta_mem.2) (sq_nonneg (wc S.D.x S.D.y))
  unfold costI
  nlinarith [mul_le_mul_of_nonneg_left (show 4*Δ*wc S.D.x S.D.y ^ 2 ≤ 32 from by linarith)
    S.D.positive.le]

omit [NeZero N] in
theorem nonnegI (D : Book (some false)) (i j : Tri.Spin N) : 0 ≤ energyI D i j := by
  unfold energyI
  split
  · exact le_rfl
  exact D.positive.le.trans (priceI D)

def Ising (p : Panel d N L false S v) (u : ℝ) :=
  modelCost (energyI S.D) (nonnegI S.D) p.logF u

omit [NeZero N] [NeZero S.m] in
theorem ising_control (p : Panel d N L false S v) (u : ℝ) :
    (Ising p u).Control 0 (32*S.D.c) 1 (Tri.turn N) := by
  refine check_control (f:=energyI S.D) (n:=nonnegI S.D) p u (fun i j => rfl) ?_
  intro b i j
  change energyI S.D i j + energyI S.D i j ≤ _
  have y := ceilingI p
  have t := p.cold
  cases b <;> cases h : i.1 <;> cases g : j.1 <;>
    norm_num [energyI,quarter,miss,modelCost,h,g] <;> linarith

end Sheet
end HH
