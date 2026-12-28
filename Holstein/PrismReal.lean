module

public import Holstein.PrismDyad

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Prism

variable {f : ℂ → ℂ} {x y a b M A R s t h η : ℝ} {z : ℂ}

def Tiny (f : ℂ → ℂ) (A : ℝ) := ∀ t : ℝ, ‖f t‖ ≤ A

theorem Tiny.step (p : Tiny f A) (b : Band R M f) (d : Differentiable ℂ f)
    (r : 1/4 ≤ R) (e : 0 < η) (h : ℝ) :
    Tiny (diff f h) ((2*A/η+512*M*η)*|h|) := by
  have g : 0 ≤ M := (norm_nonneg _).trans (b 0 (by simp;linarith))
  have t (x h : ℝ) : ‖f ↑(x+h+h)-f ↑(x+h)-(f ↑(x+h)-f x)‖ ≤ 256*M*|h|^2 := by
    have v := ((b.step d (s:=1/8) (by linarith) h).step (holo d h) (s:=0)
      (by norm_num) h) x (by simp)
    simp only [Complex.ofReal_add]
    exact v.trans_eq (by ring)
  intro x
  have u := amplify (g:=fun x : ℝ => f x) p (by positivity) t e x h
  rw [diff,← Complex.ofReal_add]
  exact u.trans_eq (by ring)

theorem Tiny.down (p : Tiny f (η^4)) (b : Band (1/2) M f) (d : Differentiable ℂ f)
    (r : 1 ≤ M) (e : 0 < η) (h : ℝ) :
    Tiny (diff f h) (514*M*η^2*|h|) := by
  intro x
  refine (p.step b d (by norm_num) (pow_pos e 2) h x).trans ?_
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [show 2*η^4/η^2 = 2*η^2 by field_simp]
  linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg η)]

theorem Tiny.twice (p : Tiny f (η^4)) (b : Band (1/2) M f) (d : Differentiable ℂ f)
    (r : 1 ≤ M) (e : 0 < η) (h : ℝ) :
    Tiny (diff (diff f h) h) (10000*M*η*|h|^2) := by
  intro x
  have g := p.down b d r e h
  refine (g.step (b.step d (s:=1/4) (by norm_num) h) (holo d h) le_rfl e h x).trans ?_
  have a : 0 ≤ M := zero_le_one.trans r
  field_simp
  nlinarith [show 0 ≤ M*η*|h|^2 by positivity]

end Prism
end HH
