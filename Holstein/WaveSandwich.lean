module

public import Holstein.WavePrekopa

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {f g h : ℝ → ℝ}

theorem reverse_midpoint (p : Density f) (q : Density g) (r : Density h)
    (e : ∀ x, h x ^ 2 ≤ f x * g x) : mass h ^ 2 ≤ mass f * mass g := by
  let a := mass f
  let b := mass g
  have i : 0 < a := p.size
  have j : 0 < b := q.size
  have u : 0 < a*b := mul_pos i j
  have z (x : ℝ) : 2*√(a*b) * h x ≤ b*f x + a*g x := by
    refine le_of_sq_le_sq ?_ (add_nonneg (mul_pos j (p.pos _)).le (mul_pos i (q.pos _)).le)
    rw [mul_pow,mul_pow,Real.sq_sqrt u.le]
    nlinarith [mul_le_mul_of_nonneg_left (e x) u.le,sq_nonneg (b*f x - a*g x)]
  have d := integral_mono (r.int.const_mul _) ((p.int.const_mul _).add (q.int.const_mul _)) z
  simp only [Pi.add_apply] at d
  rw [integral_add (p.int.const_mul _) (q.int.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul] at d
  have n : 2 * √(a*b) * mass h ≤ b*a + a*b := d
  have w : mass h ≤ √(a*b) := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr u)
    nlinarith [Real.sq_sqrt u.le]
  exact (pow_le_pow_left₀ r.size.le w 2).trans_eq (Real.sq_sqrt u.le)

theorem Density.scale (p : Density f) {s : ℝ} (y : 0 < s) :
    Density (fun x => s * f x) :=
  ⟨fun x => mul_pos y (p.pos x),continuous_const.mul p.cont,p.int.const_mul _⟩

theorem mass_scale (f : ℝ → ℝ) (s : ℝ) : mass (fun x => s*f x) = s * mass f :=
  integral_const_mul _ _

end Wave
end HH
