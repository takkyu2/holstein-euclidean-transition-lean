module

public import Holstein.ArcTotal
public import Holstein.ArcLogChord

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

def correct (τ x : ℝ) := log (total τ x)
def length := mass pad / mass base
def price := 2*length+2*length^2

theorem length_pos : 0 < length :=
  div_pos (Density.size (f:=pad) ⟨fun x => by unfold pad cover;positivity,
    by unfold pad cover;fun_prop,pad_int⟩) base_den.size

theorem price_pos : 0 < price := by
  have := length_pos
  unfold price;positivity

theorem correct_lip (ht : 0 < τ) (x y : ℝ) :
    |correct τ y - correct τ x| ≤ length*|y-x| := by
  refine (log_distance base_den.size (base_le ht x) (base_le ht y)).trans ?_
  rw [length,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (total_lip ht x y) base_den.size.le

theorem correct_cont (ht : 0 < τ) : Continuous (correct τ) :=
  (LipschitzWith.of_dist_le_mul (K:=⟨length,length_pos.le⟩) (f:=correct τ) (fun x y => by
    rw [Real.dist_eq,Real.dist_eq];exact correct_lip ht y x)).continuous

theorem correct_quad (ht : 0 < τ) (x v : ℝ) :
    |correct τ (x+v) + correct τ (x-v) - 2*correct τ x| ≤ price*v^2 := by
  have h := total_lip ht x (x+v)
  have g := total_lip ht x (x-v)
  rw [add_sub_cancel_left] at h
  rw [sub_right_comm,sub_self,zero_sub,abs_neg] at g
  refine (log_chord base_den.size (base_le ht x) (base_le ht _) (base_le ht _)
    h g (total_quad ht x v)).trans ?_
  rw [mul_pow,sq_abs,price,length]
  exact le_of_eq (by ring)

end Arc
end HH
