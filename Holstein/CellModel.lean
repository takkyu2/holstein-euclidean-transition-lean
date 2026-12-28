module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section

open Real
namespace HH
namespace Cell

/-- Two Bloch vectors after aligning the transverse directions. Each spin
records the signed axial component and the transverse length. -/
abbrev Spin := ℝ × ℝ
def len (A : Spin) := √(A.1 ^ 2 + A.2 ^ 2)
def Valid (A : Spin) := 0 ≤ A.2 ∧ A.1 ^ 2 + A.2 ^ 2 ≤ 1
def entropy (r : ℝ) := Real.binEntropy ((1+r)/2)
def freeCell (D c h : ℝ) (A B : Spin) :=
  D * A.1 * B.1 - A.2 * B.2 - h * (A.1 + B.1) - (entropy (len A) + entropy (len B)) / c
def Minimizes (D c h : ℝ) (A B : Spin) :=
  Valid A ∧ Valid B ∧ ∀ X Y, Valid X → Valid Y → freeCell D c h A B ≤ freeCell D c h X Y
def pole (u : ℝ) : Spin := (u,0)
def latitude (D h R : ℝ) : Spin := (h/(D+1),√(R^2-(h/(D+1))^2))

end Cell
end HH
