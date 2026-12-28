module

public import Holstein.GibbsTrial

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


def axis (a b : ℝ) : Op Bool := of fun i j =>
  if i then (if j then a else b) else (if j then -b else a)

theorem axis_ortho {a b : ℝ} (h : a^2 + b^2 = 1) : Ortho (axis a b) := by
  intro i j
  cases i <;> cases j <;> simp [axis,dotProduct] <;> nlinarith

theorem axis_statistics (a b r : ℝ) :
    (∑ i, coin r i * ev (axis a b i) zOp) = r * (a^2 - b^2) ∧
    (∑ i, coin r i * ev (axis a b i) raising) = r * a * b := by
  constructor <;> simp [coin,sign,ev,axis,dotProduct,zOp,raising,mulVec,diagonal_apply,unitM]
    <;> ring

theorem axis_choice {z t : ℝ} (e : z^2 + t^2 = 1) (n : 0 ≤ t) :
    ∃ a b : ℝ, a^2 + b^2 = 1 ∧ a^2 - b^2 = z ∧ 2*a*b = t := by
  have p : 0 ≤ (1+z)/2 := by nlinarith [sq_nonneg t]
  have q : 0 ≤ (1-z)/2 := by nlinarith [sq_nonneg t]
  refine ⟨√((1+z)/2),√((1-z)/2),?_,?_,?_⟩
  · rw [sq_sqrt p,sq_sqrt q];ring
  · rw [sq_sqrt p,sq_sqrt q];ring
  · apply (sq_eq_sq₀ (by positivity) n).mp
    rw [mul_pow,mul_pow,sq_sqrt p,sq_sqrt q]; linarith

def Represents (A : Cell.Spin) (U : Op Bool) :=
  Ortho U ∧ (∑ i, coin (Cell.len A) i * ev (U i) zOp) = A.1 ∧
    (∑ i, coin (Cell.len A) i * ev (U i) raising) = A.2 / 2

theorem represents {A : Cell.Spin} (v : Cell.Valid A) : ∃ U, Represents A U := by
  have w := Cell.len_sq A
  by_cases p : Cell.len A = 0
  · have z : A.1 = 0 := by rw [p] at w; nlinarith [sq_nonneg A.2]
    have t : A.2 = 0 := by rw [p,z] at w; nlinarith
    refine ⟨axis 1 0,axis_ortho (by norm_num),?_⟩
    rw [(axis_statistics ..).1,(axis_statistics ..).2,p,z,t]; norm_num
  have h : (A.1 / Cell.len A)^2 + (A.2 / Cell.len A)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,← w,div_self (pow_ne_zero _ p)]
  obtain ⟨a,b,g,y,s⟩ := axis_choice h (div_nonneg v.1 (Cell.len_nonneg _))
  refine ⟨axis a b,axis_ortho g,?_⟩
  rw [(axis_statistics ..).1,(axis_statistics ..).2,y,mul_div_cancel₀ _ p]
  constructor
  · rfl
  rw [eq_div_iff p] at s
  linarith

end Macro
end HH
