module

public import Holstein.EdgeIntegral

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Bridge

open MeasureTheory Matrix Heat Flow Word Macro Transport EndTrace Moment Phase T5

def sideEnergy (p q : Cell.Spin) (c A : ℝ) :=
  c * (Δ * (1-p.1*q.1) + p.2*q.2*Real.cos A)

theorem one_orientation (p q : Point) (c A : ℝ) (a : Bool) :
    groupWeight p q c A a = (sideEnergy (pick a p) (pick (!a) q) c A : ℂ) := by
  have diag (s : Bool) : pairPhase A s s = 1 := by simp [pairPhase]
  simp only [groupWeight,Fintype.sum_bool,integrate_micro,coefficient,diag,one_mul,
    sideEnergy,symbol,sign]
  simp
  have h := pair_conj A
  rw [Complex.ofReal_cos] at h
  linear_combination (c:ℂ)*(pick a p).2*(pick (!a) q).2/2 * h

theorem two_orientations (p q : Point) (c A : ℝ) :
    pairedWeight p q c A =
      ((sideEnergy p.2 q.1 c A + sideEnergy p.1 q.2 c A : ℝ):ℂ) := by
  rw [pairedWeight,Fintype.sum_bool,one_orientation,one_orientation,Complex.ofReal_add]
  rfl

def stiffness (c : ℝ) (s : Cell.Spin) := 2*c*s.2^2

def leading (c x y : ℝ) (s : Cell.Spin) (A : ℝ) (a b : Color) :=
  if a = .sc ∧ b = .sc then Cell.edgeS Δ c s.1 s.2 + stiffness c s*(Real.cos A-1)
  else if a = b then Cell.edgeC Δ c (zc x y) (wc x y)
  else if a ≠ .sc ∧ b ≠ .sc then 2*c*Δ*(1-zc x y^2-wc x y^2)
  else Cell.edgeCS Δ c (zc x y) s.1

theorem Z11 (c x y : ℝ) (s : Cell.Spin) (A : ℝ) (a b : Color) :
    pairedWeight (Phase.tip x y s a) (Phase.tip x y s b) c A = (leading c x y s A a b : ℂ) := by
  rw [two_orientations,Complex.ofReal_inj]
  cases a <;> cases b <;>
    simp [Phase.tip,poleP,poleM,plane,Cell.pole,sideEnergy,leading,
      Cell.edgeC,Cell.edgeCS,Cell.edgeS,stiffness,zc,wc] <;> ring

end Bridge
end HH
