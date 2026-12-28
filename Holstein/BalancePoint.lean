module

public import Holstein.Motion

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

open Phase
variable {V T : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] [Fintype T] [Nonempty T]
variable {F : ℝ → Model V (Color × T)} {B δ ε x y : ℝ}

namespace Motion
variable (h : Motion F B δ ε)
include h

theorem relative (u : x ∈ zone B) (v : y ∈ zone B) :
    |((F x).price .sc δ - (F x).price .cp δ) -
      ((F y).price .sc δ - (F y).price .cp δ) - (x-y)| ≤ (1/2) * |x-y| := by
  have p := abs_le.mp (h.change .sc u v)
  have q := abs_le.mp (h.change .cp u v)
  simp only [signal,ite_true,show (Color.cp = Color.sc) = False by decide,ite_false] at p q
  have g := mul_le_mul_of_nonneg_right h.small (abs_nonneg (x-y))
  apply abs_le.mpr
  constructor <;> linarith only [g,p.1,p.2,q.1,q.2]

theorem intersect : ∃ x ∈ middle B, (F x).Balanced δ ((F x).price .cp δ) := by
  let a := rangeField B / 2
  have i : 0 ≤ a := half_pos h.reach |>.le
  have k : -a ≤ a := by linarith
  have p := h.center_range .sc
  have q := h.center_range .cp
  have z : (0:ℝ) ∈ zone B := ⟨by linarith [h.reach],h.reach.le⟩
  have n := h.relative (x:=-a) (h.core ⟨le_rfl,k⟩) z
  have m := h.relative (x:=a) (h.core ⟨k,le_rfl⟩) z
  rw [sub_zero,abs_neg,abs_of_nonneg i] at n
  rw [sub_zero,abs_of_nonneg i] at m
  have g : 8*B + 2 ≤ a / 2 := by unfold a rangeField;linarith [h.base.nn]
  have v := intermediate_value_Icc k
    (((h.continuous .sc).sub (h.continuous .cp)).mono h.core)
  obtain ⟨x,j,t⟩ := v (show (0:ℝ) ∈ _ from
    ⟨by simp only [Pi.sub_apply];linarith only [g,p.2,q.1,(abs_le.mp n).2],
     by simp only [Pi.sub_apply];linarith only [g,p.1,q.2,(abs_le.mp m).1]⟩)
  refine ⟨x,j,fun b => ⟨h.opt x b,?_⟩⟩
  cases b
  · rfl
  · exact h.symmetric (h.core j)
  · exact sub_eq_zero.mp t

theorem single (u : x ∈ zone B) (v : y ∈ zone B)
    (j : (F x).price .sc δ = (F x).price .cp δ)
    (k : (F y).price .sc δ = (F y).price .cp δ) : x = y := by
  have p := h.relative u v
  rw [j,k,sub_self,sub_self,sub_zero,zero_sub,abs_neg] at p
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith : |x-y| ≤ 0))

end Motion

end Model

end Wall
end HH
