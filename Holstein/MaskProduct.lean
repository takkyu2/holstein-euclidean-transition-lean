module

public import Holstein.MaskTensor

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d m L K : ℕ} {w : ℝ}
open Color



def commonValue (w : ℝ) (i j : Sites d L) (a : Sites d L → Color) : ℝ :=
  w^2 * (if i=j then 2*ink (a i)^2-1 else ink (a i)*ink (a j))

theorem weighted (w r : ℝ) (x : Basis (Z8.Index d m L) K)
    (f : (Sites d L → Color) → ℝ) :
    colorMean w (fun a => r*f a) x = r * colorMean w f x := by
  rw [colorMean,colorMean,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

variable [NeZero m]

theorem physical_moment (t : 3/4 ≤ w) {i j : Sites d L} (e : i ≠ j)
    (x : Basis (Z8.Index d m L) K) :
    w^2 * colorMean w (fun c => ink (c i)*ink (c j)) x = Z8.chargeProduct m K i j x := by
  rw [two_colors w x e ink ink,ink_moment,ink_moment,sq,mul_mul_mul_comm,
    read_ink t,read_ink t]
  rfl

theorem lowers (t : 3/4 ≤ w) (i j : Sites d L) (x : Basis (Z8.Index d m L) K) :
    colorMean w (commonValue w i j) x ≤ Z8.chargeProduct m K i j x := by
  by_cases e : i=j
  · subst j
    unfold commonValue
    simp only [↓reduceIte]
    rw [weighted w _ x (fun c => 2*ink (c i)^2-1),
      one_color w x i (fun a => 2*ink a^2-1)]
    refine (mul_le_mul_of_nonneg_left (second_moment _) (sq_nonneg w)).trans ?_
    rw [← mul_pow,read_ink t,sq]
    exact le_rfl
  unfold commonValue
  simp only [ite_eq_right e]
  rw [weighted w _ x (fun c => ink (c i)*ink (c j)),physical_moment t e]

end Period
end HH
