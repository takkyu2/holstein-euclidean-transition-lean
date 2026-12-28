module

public import Holstein.ArcElastic

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

def solid (τ x : ℝ) := centre τ x - centre τ 0
def rem (τ x : ℝ) := correct τ x - correct τ 0
def wet (τ v x : ℝ) := strength τ/2*(x-v)^2

theorem solid_even (ht : 0 < τ) (x : ℝ) : solid τ (-x) = solid τ x := by
  rw [solid,centre_even ht,solid]

theorem solid_lip (ht : 0 < τ) (x y : ℝ) :
    |(solid τ x-strength τ/2*x^2) - (solid τ y-strength τ/2*y^2)| ≤ strength τ*radius*|x-y| := by
  have h := tilt_energy ht x y
  rw [abs_sub_comm] at h
  unfold solid
  exact abs_le.mpr ⟨by linarith only [tilt_energy ht y x],by linarith only [h]⟩

theorem solid_cont (ht : 0 < τ) : Continuous (solid τ) := by
  have j : Continuous (fun x => solid τ x-strength τ/2*x^2) :=
    (LipschitzWith.of_dist_le_mul (K:=⟨_,mul_nonneg (strength_pos ht).le radius_pos.le⟩)
      (fun x y => by rw [Real.dist_eq,Real.dist_eq];exact solid_lip ht x y)).continuous
  convert j.add (show Continuous (fun x : ℝ => strength τ/2*x^2) by fun_prop) using 1
  ext; simp

theorem solid_chord (ht : 0 < τ) (x v : ℝ) :
    63/64*strength τ*v^2 ≤ solid τ (x+v)+solid τ (x-v)-2*solid τ x ∧
    solid τ (x+v)+solid τ (x-v)-2*solid τ x ≤ strength τ*v^2 := by
  unfold solid
  obtain ⟨a,b⟩ := centre_bounds ht x v
  constructor <;> linarith only [a,b]

theorem solid_size (ht : 0 < τ) (x : ℝ) :
    63/128*strength τ*x^2 ≤ solid τ x ∧ solid τ x ≤ strength τ/2*x^2 := by
  have h := solid_chord ht 0 x
  rw [zero_add,zero_sub,solid_even ht,show solid τ 0 = 0 from sub_self _] at h
  constructor <;> linarith only [h.1,h.2]

end Arc
end HH
