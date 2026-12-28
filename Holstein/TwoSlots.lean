module

public import Holstein.StripHeat

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
    {E : I → ℝ} {A B P Q : COp I} {z : ℂ} {u t : ℝ}

def MatStrip (t : ℝ) (D : ℂ → COp I) := ∀ i j, Strip t (fun z => D z i j)

omit [Fintype I] [DecidableEq I] in
theorem mat_const (t : ℝ) (A : COp I) : MatStrip t (fun _ => A) :=
  fun _ _ => const_strip _ _

omit [DecidableEq I] in
theorem MatStrip.mul {D F : ℂ → COp I} (a : MatStrip t D) (b : MatStrip t F) :
    MatStrip t (fun z => D z * F z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Strip.sum (fun k => (a i k).mul (b k j))

omit [DecidableEq I] in
theorem MatStrip.trace {D : ℂ → COp I} (a : MatStrip t D) :
    Strip t (fun z => Matrix.trace (D z)) := Strip.sum (fun i => a i i)

omit [Fintype I] in
theorem heat_strip (t : ℝ) (E : I → ℝ) : MatStrip t (ray E) := by
  intro i j
  by_cases h : i = j
  · subst j
    simp only [ray,diagonal_apply_eq]
    exact exp_strip _ _
  · simp only [ray,diagonal_apply_ne _ h]
    exact const_strip _ _

theorem compare_slots (E : I → ℝ) (P A B Q : COp I) {C s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t)
    (l : ∀ z : ℂ, z.re = 0 →
      ‖trace (P * ray E z * A * ray E ((s+t:ℝ)-z) * B * Q)‖ ≤ C)
    (r : ∀ z : ℂ, z.re = s+t →
      ‖trace (P * ray E z * A * ray E ((s+t:ℝ)-z) * B * Q)‖ ≤ C) :
    ‖trace (P * ray E s * A * ray E t * B * Q)‖ ≤ C := by
  have d := heat_strip (s+t) E
  have b : MatStrip (s+t) (fun z => ray E ((s+t:ℝ)-z)) :=
    fun i j => (d i j).flip
  have p := (((((mat_const _ P).mul d).mul (mat_const _ A)).mul b).mul (mat_const _ B)).mul
    (mat_const _ Q)
  simpa only [Complex.ofReal_add,add_sub_cancel_left] using
    p.trace.max hs (le_add_of_nonneg_right ht) l r

end Word
end HH
