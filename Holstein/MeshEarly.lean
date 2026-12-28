module

public import Holstein.MeshWalk

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Mesh

open Word Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
    {q : List ℝ} {δ x s : ℝ} {n : ℕ}
    {h a f : COp I} {z w : ℂ} {C B ε : ℝ}


theorem early (l : control h a f z w δ ε B) (d : control h a f z w 0 C B)
    (p : 0 < s) (k : δ ≤ 1) (j : 0 ≤ C) (b : 0 ≤ B) (g : fits [] x s n) :
    ‖diff h a f z w [] x s n‖ ≤ (ε + C*B*max (δ-x) 0)*(1+s*B)^n := by
  induction n generalizing x with
  | zero =>
    have g₀ : δ ≤ waiting [] x := by rw [at_stop g];exact k
    refine (travel l p g g₀).trans ?_
    simp [show max (δ-x) 0 = 0 from max_eq_right (sub_nonpos.mpr g₀)]
  | succ n ih =>
    by_cases u : δ ≤ x+s
    · have e := g.skip p
      have i := g.emit p
      refine (cost_step h a f z w [] x p n).trans ((add_le_add
        (travel l p e u) (mul_le_mul_of_nonneg_left (travel l p i u) p.le)).trans ?_)
      refine le_trans (b:=ε*(1+s*B)^(n+1)) (le_of_eq ?_) ?_
      · simp only [List.nil_append,List.length_nil,List.length_singleton,pow_zero,pow_succ]
        ring
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg j b) (le_max_right ..))) (by positivity)
    have i := g.emit p
    refine (cost_step h a f z w [] x p n).trans ((add_le_add
      (ih (g.skip p)) (mul_le_mul_of_nonneg_left (travel d p i (waited_zero i)) p.le)).trans ?_)
    have m : 0 ≤ ε := by
      have y := l [] (by simp [legal]) k
      simpa using (norm_nonneg _).trans y
    refine le_trans (b:=(ε+C*B*max (δ-x) 0)*(1+s*B)^n) (le_of_eq ?_) ?_
    · simp only [List.nil_append,List.length_singleton,pow_one,
        max_eq_left (show 0 ≤ δ-(x+s) by linarith),max_eq_left (show 0 ≤ δ-x by linarith)]
      ring
    have y : 0 ≤ max (δ-x) 0 := le_max_right ..
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by nlinarith) (Nat.le_succ _)) (by positivity)

end Mesh
end HH
