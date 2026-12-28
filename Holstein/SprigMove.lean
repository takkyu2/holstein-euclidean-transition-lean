module

public import Holstein.BendRewind
public import Holstein.WardGauge

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Sprig

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join Period Bend
variable {ρ₀ : Option Bool}
variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (g : E → V × V) (q : E → ℂ) (z : V → Sew.Tag)

def height (p : W → ℝ) (i : State W K) := ∑ x, p x * charge (i x)

def dial (p : W → ℝ) (i : State W K) := Complex.exp (-Complex.I * height p i / 2)

theorem step (o : Layout W) (p : W → ℝ) (x : W) (γ : Bool) {i j : State W K}
    (h : mode K o x γ i j ≠ 0) : height p i + p x = height p j := by
  simp only [mode,Sew.line,mul_diagonal,slot_place] at h
  split at h
  · next a =>
    have b := Marks.annihilates γ (x:=i x) (y:=j x) (left_ne_zero_of_mul h)
    have d : ∑ z ∈ univ.erase x, p z*charge (i z) = ∑ z ∈ univ.erase x, p z*charge (j z) :=
      sum_congr rfl fun z e => by rw [(patch i j x).mp a z (mem_erase.mp e).1]
    rw [height,height,← add_sum_erase _ _ (mem_univ x),← add_sum_erase _
      (fun z => p z*charge (j z)) (mem_univ x),d,← b]
    ring
  simp at h

theorem drift (o : Layout W) (p : W → ℝ) (x y : W) (γ : Bool) {i j : State W K}
    (h : ((mode K o x γ)ᵀ * mode K o y γ) i j ≠ 0) :
    height p i - height p j = p x - p y := by
  rw [Matrix.mul_apply] at h
  obtain ⟨k,_,r⟩ := exists_ne_zero_of_sum_ne_zero h
  have a := step o p x γ (i:=k) (j:=i) (left_ne_zero_of_mul r)
  have b := step o p y γ (i:=k) (j:=j) (right_ne_zero_of_mul r)
  rw [← a,← b];ring

theorem transfer (o : Layout W) (p : W → ℝ) (x y : W) (r γ : Bool) {i j : State W K}
    (h : arrow K o x y r γ i j ≠ 0) :
    height p i - height p j = sign r * (p x - p y) := by
  cases r
  · simpa [sign] using drift o p x y γ h
  simp [sign,drift o p y x γ h]

end Sprig
end HH
