module

public import Holstein.PureWord

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Port

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Phase.Color

variable {ρ₀ : Option Bool} {c H x y r U k : ℝ} {s : Cell.Spin} {h : ℕ → ℝ}


/-- A pure limit can be taken either at an interior field or at the
crossing with a diverging rescaled distance. -/
structure Single (a : Bool) (c H x y : ℝ) (s : Cell.Spin) : Prop where
  cpos : 0 < c
  inside : |H| < Δ
  gap : 3/4 ≤ wc x y
  r_bound : 1/3 < s.2
  jump_pos : 0 < jump x y s

def Pinned (a : Bool) (c H x y : ℝ) (s : Cell.Spin) (h : ℕ → ℝ) :=
  Tendsto h atTop (𝓝 H) ∧ ∀ g, Continuous g → Masked g → ∀ w,
    Tendsto (fun n => wordValue (Fin n) c (h n) g w)
      atTop (𝓝 (pureValue x y s a (test g w)))

abbrev Means (mode : Option Bool) (c H x y : ℝ) (s : Cell.Spin) :=
  match mode with
  | none => Meeting c H x y s
  | some a => Single a c H x y s

abbrev DataAt (mode : Option Bool) (c H x y : ℝ) (s : Cell.Spin) (r : ℝ) (h : ℕ → ℝ) :=
  match mode with
  | none => Center c H r h
  | some a => Pinned a c H x y s h

structure Book (mode : Option Bool) where
  c : ℝ
  H : ℝ
  x : ℝ
  y : ℝ
  s : Cell.Spin
  r : ℝ
  h : ℕ → ℝ
  meet : Means mode c H x y s
  center : DataAt mode c H x y s r h
  pos : 0 < r

abbrev Junction := Book none

theorem Book.positive (D : Book ρ₀) : 0 < D.c := by
  cases ρ₀ <;> exact D.meet.cpos

theorem Book.latitude (D : Book ρ₀) : 1/3 < D.s.2 := by
  cases ρ₀ <;> exact D.meet.r_bound

theorem Book.slope (D : Book ρ₀) : 0 < jump D.x D.y D.s := by
  cases ρ₀ <;> exact D.meet.jump_pos

end Port
end HH
