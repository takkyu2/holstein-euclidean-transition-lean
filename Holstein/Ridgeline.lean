module

public import Holstein.FreeChange

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

open Phase
variable {V T : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] [Fintype T] [Nonempty T]
variable {F : ℝ → Model V (Color × T)} {B δ ε x y : ℝ}

def Ridge (f : ℝ → ℝ) (B y γ r : ℝ) :=
  ∀ x ∈ zone B, |f x - f y - max (x-y) 0| ≤ γ*|x-y| + r

namespace Motion
variable (h : Motion F B δ ε)
include h

theorem between (u : x ∈ zone B) (v : y ∈ zone B)
    (a : Color) :
    (F y).price a δ + (x-y)*signal a - (ε+δ)*|x-y| ≤ (F x).pressure := by
  linarith only [(abs_le.mp (h.change a u v)).1,(F x).true_price (h.opt x a).choose_spec]

theorem ridge (v : y ∈ zone B) {w r : ℝ} (e : (F y).Balanced δ w)
    (j : w ≤ (F y).pressure) (b : (F y).pressure ≤ w + r) :
    Ridge (fun x => (F x).pressure) B y (ε+δ) r := by
  intro x u
  apply abs_le.mpr
  constructor
  · have g := h.between u v .cp
    have l := h.between u v .sc
    rw [(e .cp).2,signal,ite_eq_right (by decide : Color.cp ≠ .sc),mul_zero] at g
    rw [(e .sc).2,signal,ite_eq_left rfl,mul_one] at l
    rcases le_total (x-y) 0 with t|t
    · rw [max_eq_right t];linarith only [g,b]
    · rw [max_eq_left t];linarith only [l,b]
  · have g := (h.bias _ u _ v).whole_step _
    linarith only [g,b,j,mul_nonneg h.nn (abs_nonneg (x-y))]

end Motion

end Model

end Wall
end HH
