module

public import Holstein.MeshTime

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Mesh

open Word Matrix

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {q : List ℝ} {δ x s : ℝ} {n : ℕ}


def run (h : COp I) (x : ℝ) := NormedSpace.exp (x • h)
def unitStep (h a : COp I) (s : ℝ) := run h s * (1 + s • a)
def seq (h a : COp I) (q : List ℝ) := (q.map (fun x => run h x * a)).prod
def read (h a f : COp I) (q : List ℝ) (x s : ℝ) (n : ℕ) :=
  trace (f * seq h a q * run h x * (unitStep h a s)^n)

def diff (h a f : COp I) (z w : ℂ) (q : List ℝ) (x s : ℝ) (n : ℕ) :=
  read h a f q x s n - z*w^q.length*(1+s*w)^n

omit [Nonempty I] in
theorem run_add (h : COp I) (x y : ℝ) : run h (x+y) = run h x * run h y := by
  rw [run,run,run,add_smul,Matrix.exp_add_of_commute _ _
    (((Commute.refl h).smul_left x).smul_right y)]

omit [Nonempty I] in
theorem read_succ (h a f : COp I) (q : List ℝ) (x s : ℝ) (n : ℕ) :
    read h a f q x s (n+1) =
      read h a f q (x+s) s n + s • read h a f (q ++ [x+s]) 0 s n := by
  have z : run h 0 = 1 := by simp [run]
  have r : seq h a (q ++ [x+s]) = seq h a q * (run h (x+s) * a) := by simp [seq]
  rw [read,pow_succ',read,read,z,Matrix.mul_one,r,run_add]
  simp only [unitStep,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,
    Matrix.mul_smul,Matrix.smul_mul,trace_add,trace_smul,Matrix.mul_assoc]

omit [Nonempty I] in
theorem diff_succ (h a f : COp I) (z w : ℂ) (q : List ℝ) (x s : ℝ) (n : ℕ) :
    diff h a f z w q x s (n+1) =
      diff h a f z w q (x+s) s n + (s:ℂ)*diff h a f z w (q ++ [x+s]) 0 s n := by
  rw [diff,read_succ,diff,diff,List.length_append,List.length_singleton,pow_succ,pow_succ,
    Complex.real_smul]
  ring

theorem run_limit (h a : COp I) :
    Tendsto (fun n => unitStep h a (Product.step n) ^ n) atTop (𝓝 (NormedSpace.exp (h+a))) := by
  apply Product.limit (f:=unitStep h a)
  · have e : HasDerivAt (fun s : ℝ => 1+s • a) a 0 := by
      simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add 1
    simpa [unitStep,run] using! (Product.starts h).mul e
  · simp [unitStep,run]

end Mesh
end HH
