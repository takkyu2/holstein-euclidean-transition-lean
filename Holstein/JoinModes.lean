module

public import Holstein.JoinLine

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Join

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}


variable (a : Layout (V × X)) (b : Layout (W × X))

theorem arm_L (h : Bool) (x : V × X) (r γ : Bool) :
    rel (cut V W X (Ion K)) (arm K (both a b) h (L W x) r γ) =
      tensor (arm K a h x r γ) (if h then P (W × X) K else 1) := by
  rw [arm,line_L]
  cases h
  · change tensor (arm K a false x r γ) (trail K fun _ : W × X => false) = _
    rw [blank];rfl
  rfl

theorem arm_R (h : Bool) (x : W × X) (r γ : Bool) :
    rel (cut V W X (Ion K)) (arm K (both a b) h (R V x) r γ) =
      tensor (if h then 1 else P (V × X) K) (arm K b h x r γ) := by
  rw [arm,line_R]
  cases h
  · rfl
  change tensor (trail K fun _ : V × X => false) (arm K b true x r γ) = _
  rw [blank];rfl

theorem hop_L (x y : V × X) :
    rel (cut V W X (Ion K)) (hopMode K (both a b) (L W x) (L W y)) =
      tensor (hopMode K a x y) 1 := by
  simp only [hopMode,rel_sum,rel_plus,rel_mul,rel_T,mode_L,ten_T,transpose_one,ten_mul,
    Matrix.one_mul,sum_left,add_left]

theorem hop_R (x y : W × X) :
    rel (cut V W X (Ion K)) (hopMode K (both a b) (R V x) (R V y)) =
      tensor 1 (hopMode K b x y) := by
  have d : (P (V × X) K)ᵀ = P (V × X) K := diagonal_transpose _
  simp only [hopMode,rel_sum,rel_plus,rel_mul,rel_T,mode_R,ten_T,d,ten_mul,PP,
    sum_right,add_right]

end Join
end HH
