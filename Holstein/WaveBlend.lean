module

public import Holstein.WaveStiff

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}

def blend (U V : E → ℝ) (x : E) := (U x + V x)/2

omit [InnerProductSpace ℝ E] in
theorem chord_blend (U V : E → ℝ) (x v) :
    chord (blend U V) x v = (chord U x v + chord V x v)/2 := by
  simp only [chord,blend];ring

theorem Stiff.blend_of (p : Stiff I k U) (q : Stiff I k V) :
    Stiff I k (blend U V) := by
  refine ⟨fun x v => ((p.regular x v).add (q.regular x v)).div_const _,p.pos,?_,?_⟩
  · intro v u x
    rw [chord_blend]
    linarith only [p.bond v u x,q.bond v u x]
  intro v
  obtain ⟨C,r⟩ := p.margin v
  obtain ⟨D,j⟩ := q.margin v
  refine ⟨(C+D)/2,fun t y z e x => ?_⟩
  rw [chord_blend];linarith only [r t y z e x,j t y z e x]

def Lip (I : Submodule ℝ E) (U V : E → ℝ) (s : ℝ) :=
  ∀ (x u : E), u ∈ I → |V (x+u) - U (x+u) - (V x - U x)| ≤ s * ‖u‖

theorem Lip.symm (p : Lip I U V s) : Lip I V U s := by
  intro x u h
  rw [show U (x+u)-V (x+u)-(U x - V x) = -(V (x+u)-U (x+u)-(V x-U x)) by ring,abs_neg]
  exact p x u h

theorem Lip.first (p : Lip I U V s) : Lip I U (blend U V) (s/2) := by
  intro x u h
  simp only [blend]
  rw [show (U (x+u)+V (x+u))/2-U (x+u)-((U x+V x)/2-U x) =
    (V (x+u)-U (x+u)-(V x-U x))/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [p x u h]

theorem Lip.last (p : Lip I U V s) : Lip I (blend U V) V (s/2) := by
  rw [show blend U V = blend V U from funext fun _ => by rw [blend,blend,add_comm]]
  exact p.symm.first.symm

theorem Lip.along (p : Lip I U V s) (q : Lip I W Z s) :
    Lip I (blend U W) (blend V Z) s := by
  intro x u h
  have i := abs_le.mp (p x u h)
  have j := abs_le.mp (q x u h)
  simp only [blend]
  rw [abs_le]
  constructor <;> linarith only [i.1,i.2,j.1,j.2]

theorem Lip.trans (p : Lip I U V s) (q : Lip I V W t) : Lip I U W (s+t) := by
  intro x u h
  have i := abs_le.mp (p x u h)
  have j := abs_le.mp (q x u h)
  rw [abs_le]
  constructor <;> linarith only [i.1,i.2,j.1,j.2]

end Wave
end HH
