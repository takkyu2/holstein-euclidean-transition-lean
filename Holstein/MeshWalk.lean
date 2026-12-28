module

public import Holstein.MeshStep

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

def moment (h a f : COp I) (q : List ℝ) := trace (run h (1-q.sum)*f*seq h a q)
def control (h a f : COp I) (z w : ℂ) (δ C B : ℝ) :=
  ∀ q, legal q → δ ≤ initial q → ‖moment h a f q - z*w^q.length‖ ≤ C*B^q.length

theorem cost_step (h a f : COp I) (z w : ℂ) (q : List ℝ) (x : ℝ) (p : 0 < s) (n : ℕ) :
    ‖diff h a f z w q x s (n+1)‖ ≤ ‖diff h a f z w q (x+s) s n‖ +
      s*‖diff h a f z w (q ++ [x+s]) 0 s n‖ := by
  rw [diff_succ]
  refine (norm_add_le ..).trans_eq ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]

theorem travel (d : control h a f z w δ C B) (p : 0 < s)
    (g : fits q x s n) (l : δ ≤ waiting q x) :
    ‖diff h a f z w q x s n‖ ≤ C*B^q.length*(1+s*B)^n := by
  induction n generalizing q x with
  | zero =>
    rw [diff,read,pow_zero,Matrix.mul_one,pow_zero,mul_one,pow_zero,mul_one,g.endpoints.2,
      trace_mul_comm,← Matrix.mul_assoc]
    rw [at_stop g] at l
    exact d q g.endpoints.1 l
  | succ n ih =>
    have b := waited q x p.le
    refine (cost_step h a f z w q x p n).trans ((add_le_add
      (ih (g.skip p) (l.trans b.1))
      (mul_le_mul_of_nonneg_left (ih (g.emit p) (l.trans b.2)) p.le)).trans_eq ?_)
    rw [List.length_append,List.length_singleton,pow_succ B,pow_succ]
    ring

end Mesh
end HH
