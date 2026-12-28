module

public import Holstein.Charges

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Phase

open Matrix Heat Flow Word Macro Transport EndTrace Moment

variable {X : Type} [Fintype X] [DecidableEq X]

variable {c h : ℝ} {A B M : Op (Spins X)}
variable {k l : ℤ} {u R : ℝ}

inductive Color | cp | cm | sc
  deriving DecidableEq

instance : Fintype Color := ⟨{.cp, .cm, .sc},fun a => by cases a <;> simp⟩

open Color

def mask : Color → Cell.Spin → ℝ
  | cp => fun p => ramp ((p.1-p.2)/2)
  | cm => fun p => ramp ((p.2-p.1)/2)
  | sc => fun p => 1 - ramp ((p.1-p.2)/2) - ramp ((p.2-p.1)/2)

def tip (x y : ℝ) (s : Cell.Spin) : Color → Point
  | cp => poleP x y
  | cm => poleM x y
  | sc => plane s

def massAt (r l : ℝ) : Color → ℝ
  | cp | cm => 1 / (2 + exp l * r)
  | sc => exp l * r / (2 + exp l * r)

theorem massAt_pos {r : ℝ} (p : 0 < r) (l : ℝ) (a : Color) : 0 < massAt r l a := by
  cases a <;> unfold massAt <;> positivity

theorem ramp_bounds (u : ℝ) : 0 ≤ ramp u ∧ ramp u ≤ 1 := by
  exact ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem mask_bounds (a : Color) (p : Cell.Spin) : 0 ≤ mask a p ∧ mask a p ≤ 1 := by
  have v := ramp_bounds ((p.1-p.2)/2)
  have w := ramp_bounds ((p.2-p.1)/2)
  cases a with
  | cp => exact v
  | cm => exact w
  | sc =>
    rw [mask]
    constructor
    · rcases le_total p.1 p.2 with e|e
      · have b : ramp ((p.1-p.2)/2) = 0 := by
          rw [ramp,max_eq_left (by linarith),min_eq_right zero_le_one]
        linarith [w.2]
      have b : ramp ((p.2-p.1)/2) = 0 := by
        rw [ramp,max_eq_left (by linarith),min_eq_right zero_le_one]
      linarith [v.2]
    linarith [v.1,w.1]

theorem mask_ok (a : Color) : Masked (mask a) := by
  intro p _
  obtain ⟨d,t⟩ := mask_bounds a (p.1.1,p.2.1)
  rwa [chargeRead,abs_of_nonneg d]

theorem mask_cont (a : Color) : Continuous (mask a) := by
  cases a <;> unfold mask ramp <;> fun_prop

theorem mask_sum (p : Cell.Spin) : mask cp p + mask cm p + mask sc p = 1 := by
  unfold mask
  ring

theorem color_test {x y : ℝ} (s : Cell.Spin) (v : 3/4 ≤ wc x y) (a b : Color) :
    chargeRead (mask a) (tip x y s b) = if a = b then 1 else 0 := by
  obtain ⟨f,g,h,i,j,k⟩ := endpoints v
  obtain ⟨l,m,n⟩ := plane_color s
  cases a <;> cases b
  · exact f
  · exact i
  · exact l
  · exact g
  · exact j
  · exact m
  · exact h
  · exact k
  exact n

def term (X : Type) [Fintype X] [DecidableEq X] (R : ℝ) (a : Color) (k : ℤ) :=
  if k = 0 then readOp X (mask a) else if a = sc then band X R k else 0
def modes (m : ℕ) : Finset ℤ := Icc (-(2*m:ℤ)) (2*m)
def insertColor (X : Type) [Fintype X] [DecidableEq X] (R : ℝ) (a : Color) :=
  ∑ k ∈ modes (Fintype.card X), term X R a k

theorem term_shift (X : Type) [Fintype X] [DecidableEq X] (R : ℝ) (a : Color) (k : ℤ) :
    Shifts (term X R a k) k := by
  rw [term]
  split
  · subst k
    exact diag_shift (fun i : Spins X => mask a (pairZ i))
  split
  · exact band_shift X R k
  intro i j h
  exact (h rfl).elim

theorem in_modes {m : ℕ} : k ∈ modes m ↔ k.natAbs ≤ 2*m := by
  rw [modes,mem_Icc]
  omega

end Phase
end HH
