module

public import Holstein.CoveOrbit
public import Holstein.CoveSlide

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Cove

open scoped ENNReal
open Sea Period Wave Glow Globe Grove Rail
variable {d L b n m N : ℕ} [NeZero L] {x y z : Sites d L}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ p t : ℝ} {u v : Loop.Chain d L ℤ}
    {i j : Roads d L} {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}

theorem pole_lift (x : Sites d L) (n : ℤ) :
    Arc.step n • pole x = Loop.lift (Loop.Gd (fun i => if i = x then n else 0)) := by
  rw [Loop.lift_grad]
  ext e
  simp only [pole,PiLp.smul_apply,grad_eval,Function.comp_apply,smul_eq_mul,Arc.step]
  split_ifs <;> simp

theorem slide_grad (m : Measurable O) (p : periodic O) (D : Glow.Field d L)
    (f : Sites d L → ℝ) : mean (axes d L) O (D + grad f) = mean (axes d L) O D := by
  refine congrArg (scale _ * ·) (slide m ?_ ?_ _)
  · intro u h x n
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rw [pole_lift]
    exact (p _).2 x
  rw [axes_space]
  exact ⟨f,fun _ _ => rfl⟩

theorem same_grad (D : Glow.Field d L)
    (q : ∀ f, O (D+grad f) = P (D+grad f)) : mean (axes d L) O D = mean (axes d L) P D := by
  apply same D
  rw [axes_space]
  rintro H ⟨f,t⟩
  rw [show H = grad f from by ext e;exact t e (mem_univ e),q]

end Cove
end HH
