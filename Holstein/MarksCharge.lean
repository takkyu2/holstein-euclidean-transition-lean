module

public import Holstein.PeriodLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Marks

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period

variable {m K N : ℕ} {W V E : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype E]


theorem annihilates (γ : Bool) {x y : Ion K} (h : electronOp K (annihilator γ) x y ≠ 0) :
    charge x + 1 = charge y := by
  have e := left_ne_zero_of_mul h
  change annihilator γ x.1 y.1 ≠ 0 at e
  simp only [annihilator,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,unitM,of_apply] at e
  rcases x with ⟨⟨p,s⟩,i⟩
  rcases y with ⟨⟨q,r⟩,j⟩
  cases p <;> cases q <;> cases s <;> cases r <;>
    simp [sign,charge] at e ⊢

theorem transport (o : Layout W) (x : W) (γ : Bool) {i j : State W K}
    (h : mode K o x γ i j ≠ 0) : numberQ i + 1 = numberQ j := by
  simp only [mode,Sew.line,mul_diagonal,slot_place] at h
  split at h
  · next a =>
    have b := annihilates γ (x:=i x) (y:=j x) (left_ne_zero_of_mul h)
    have d : ∑ z ∈ univ.erase x, charge (i z) = ∑ z ∈ univ.erase x, charge (j z) :=
      sum_congr rfl fun z e => by rw [(patch i j x).mp a z (mem_erase.mp e).1]
    rw [numberQ,numberQ,← add_sum_erase _ _ (mem_univ x),← add_sum_erase _
      (fun z => charge (j z)) (mem_univ x),d,← b]
    ring
  simp at h

theorem hop_same (o : Layout W) (x y : W) (γ : Bool) {i j : State W K}
    (h : numberQ i ≠ numberQ j) :
    ((mode K o x γ)ᵀ * mode K o y γ) i j = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun k _ => ?_
  by_contra b
  exact h ((transport o x γ (i:=k) (j:=i) (left_ne_zero_of_mul b)).symm.trans
    (transport o y γ (right_ne_zero_of_mul b)))

theorem hop_zero (o : Layout W) (x y : W) {i j : State W K} (h : numberQ i ≠ numberQ j) :
    hopMode K o x y i j = 0 := by
  simp only [hopMode,Matrix.sum_apply,Matrix.add_apply,hop_same o _ _ _ h,zero_add,sum_const_zero]

end Marks
end HH
