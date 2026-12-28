module

public import Holstein.EdgeLaw

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Bridge

open MeasureTheory Matrix Heat Flow Word Macro Transport EndTrace Moment Phase T5

def selfEnergy (c x y : ℝ) (s : Cell.Spin) (a : Color) :=
  if a = .sc then Cell.edgeS Δ c s.1 s.2 else Cell.edgeC Δ c (zc x y) (wc x y)

def penalty (c x y : ℝ) (s : Cell.Spin) (A : ℝ) (a b : Color) :=
  (selfEnergy c x y s a+selfEnergy c x y s b)/2 - leading c x y s A a b

def Peierls (c x y : ℝ) (s : Cell.Spin) :=
  c/5 < stiffness c s ∧
  ∀ A a b, penalty c x y s A a b ≥
   if a = b then (if a = .sc then stiffness c s * (1-Real.cos A) else 0)
   else if a = .sc ∨ b = .sc then 2*stiffness c s else stiffness c s

theorem local_costs {c x y H : ℝ} {s : Cell.Spin} (p : Meeting c H x y s) :
    Peierls c x y s := by
  obtain ⟨h,_,l,k⟩ := p.edges
  refine ⟨h,fun A a b => ?_⟩
  cases a <;> cases b <;>
    simp [penalty,selfEnergy,leading,stiffness] <;> linarith

theorem cos_penalty (c x y : ℝ) (s : Cell.Spin) (A : ℝ) :
    penalty c x y s A .sc .sc = stiffness c s * (1-Real.cos A) := by
  simp [penalty,selfEnergy,leading]
  ring

theorem centers {c x y : ℝ} {s : Cell.Spin} (d : ℕ) (l : ℝ) :
    Real.log (massAt (Ratio d c x y s) l .sc / massAt (Ratio d c x y s) l .cp) +
      d * (selfEnergy c x y s .sc-selfEnergy c x y s .cp) = l := by
  have h : 2 + exp l * Ratio d c x y s ≠ 0 := by unfold Ratio; positivity
  simp only [massAt,selfEnergy,ite_true,show (Color.cp = Color.sc) = False by decide,ite_false]
  rw [div_div_div_cancel_right₀ h,div_one,Ratio,← Real.exp_add,Real.log_exp,exchangeCost]
  ring

/-- The tricolor coefficients and penalties follow by integration for all field angles. -/
theorem matched_edges (c : ℝ) (hc : 1000000 ≤ c) :
    ∃ H x y s, Meeting c H x y s ∧ Peierls c x y s ∧
      ∀ A a b, pairedWeight (Phase.tip x y s a) (Phase.tip x y s b) c A =
        (leading c x y s A a b : ℂ) := by
  obtain ⟨H,x,y,s,h⟩ := meeting_exists c hc
  exact ⟨H,x,y,s,h,local_costs h,Z11 c x y s⟩

end Bridge
end HH
