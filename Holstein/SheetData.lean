module

public import Holstein.AtlasFrame
public import Holstein.BendWeighted
public import Holstein.MaskPhysical
public import Holstein.HarmonicAverage

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Wall.Model Tri Gas Web

variable {d N L : ℕ} [NeZero L] [NeZero N] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} [NeZero S.m] {v : ℝ}


structure Panel (d N L : ℕ) (a : Bool) (S : Trial ρ₀) (v : ℝ) : Prop where
  lo : 2 ≤ d
  hi : d ≤ 3
  sizeL : 3 ≤ L
  period : 600 ≤ L
  sizeN : 2*(S.m+1) < N
  hop : 0 < S.t
  view : Atlas.Frame a d S.D v
  sharp : ∃ ε, Precise S ε

omit [NeZero L] [NeZero N] [NeZero S.m] in
theorem Panel.cold (p : Panel d N L a S v) : 1000000 ≤ S.D.c := p.view.cold

omit [NeZero L] [NeZero N] [NeZero S.m] in
theorem Panel.in_zone (p : Panel d N L a S v) : v ∈ zone (32*S.D.c) := by
  have t := abs_le.mp p.view.span
  unfold zone rangeField
  constructor <;> linarith [t.1,t.2,p.cold]

def fee (S : Trial ρ₀) (v : ℝ) (x : Config d N L) :=
  tray S (v / slope S.D) x * exp (totalW S.D x)

def localF (S : Trial ρ₀) (v : ℝ) (x : Config d N L) :=
  activities (formula S) v x

variable (p : Panel d N L a S v)

omit [NeZero N] [NeZero S.m] in
theorem Panel.light (p : Panel d N L a S v) (x : Config d N L) :
    (grid p.hi L).Light (localF S v x) :=
  p.sharp.elim fun _ h => Shard.light p.hi p.sizeL p.period S p.lo p.cold p.hop h p.in_zone x

omit [NeZero N] [NeZero S.m] in
theorem Panel.inflate (p : Panel d N L a S v) (x : Config d N L) :
    (grid p.hi L).Light (Net.inflate dust (localF S v x)) :=
  p.sharp.elim fun _ h => Shard.inflated p.hi p.sizeL p.period S p.lo p.cold p.hop h p.in_zone x

def keep (o : Option Bool) (x : Config d N L) := ∀ i, o = none ∨ (x i).1 ≠ .sc

omit [NeZero L] [NeZero N] [NeZero S.m] in
theorem chip_pos (S : Trial ρ₀) (v : ℝ) (N : ℕ) (h : 0 < N) (i : Color) :
    0 ≤ chip S N v i ∧ (0 < chip S N v i ↔ ρ₀ = none ∨ i ≠ .sc) := by
  have t : 0 < unitW S N v i := by
    unfold unitW
    exact div_pos (mul_pos (mul_pos (part_pos ..) (density_pos _ _)) (exp_pos _)) (by positivity)
  rw [peel_chip]
  cases ρ₀ <;> cases i <;> simp [Period.bill,t,t.le,show (0:ℝ) < 2 by norm_num]

end Sheet
end HH
