module

public import Holstein.PeriodGrand

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d N L : ℕ} [NeZero N] [NeZero L]


def styleU (D : Book ρ₀) (u : ℂ) : Tri.Spin N → Sew.Tag := style (u/slope D)

def Z (R : Trial ρ₀) [NeZero R.m] (d L : ℕ) [NeZero L] (u : ℝ) :=
  Macro.part (HH.ham R.K (Z8.wire d R.m L) R.t (Z8.field R.m R.t (atU R u))) R.time

theorem partition (R : Run) [NeZero R.m] (s : 2*R.m < N) (ht : 0 < R.t) (h : 3 ≤ L)
    (d : ℕ) (u : ℝ) :
    (Z R d L u : ℂ) =
      ∑ x : Tri.Config d N L, (massW R (u / slope R.D) x:ℂ) *
        Sew.read R (streets d L) (styleU R.D u ∘ x) := by
  have z := total_graph R s (u / slope R.D) h d
  rw [Z,offset,change_mu]
  simpa only [refH,styleU,chart R ht,Complex.ofReal_div] using z.symm

def fieldBase (D : Junction) := 2*zc D.x D.y / slope D
def self (D : Junction) (a : Color) := selfEnergy D.c D.x D.y D.s a
def offsetW (R : Run) (N d : ℕ) :=
  log (partAt R.D R.m / ((2+R.D.r) * (2*N))) + d * self R.D .cp

theorem charge_split (D : Junction) (a : Color) (u : ℝ) :
    (u / slope D) * zsum (peak D a) =
      fieldBase D * u + u * Wall.Model.signal a := by
  have p : 0 < slope D := D.meet.jump_pos
  cases a <;>
    simp [fieldBase,peak,Port.face,zsum,tip,poleP,poleM,plane,Cell.pole,Wall.Model.signal] <;>
    field_simp <;> simp only [slope,jump,zc] <;> ring

theorem value (D : Junction) (d : ℕ) (r : D.r = Ratio d D.c D.x D.y D.s) (a : Color) :
    massAtPeak D a = exp (d * self D .cp - d * self D a) / (2+D.r) := by
  cases a <;> simp [massAtPeak,portion,massAt,self,selfEnergy]
  rw [← mul_sub];exact congrArg (fun x => x / (2+D.r)) r

end Period
end HH
