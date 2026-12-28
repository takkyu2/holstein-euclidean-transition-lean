module

public import Holstein.Twin

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Fold

open Word Matrix

variable {P : Type} [Fintype P]

def seam (a b : Side P) := ∑ p, twin (a.arm p) (b.arm p)

def join (a b : Side P) :=
  (twin a.bulk (1:COp b.state) + twin (1:COp a.state) b.bulk) + seam a b

def layer (x : ℝ) (a b : Side P) :=
  twin (1+x • a.bulk) (1+x • b.bulk) + x • seam a b

def piece (x : ℝ) (a : Side P) : Option P → COp a.state
  | none => 1+x • a.bulk
  | some p => √x • a.arm p

theorem layer_sum {x : ℝ} (h : 0 ≤ x) (a b : Side P) :
    layer x a b = ∑ i, twin (piece x a i) (piece x b i) := by
  simp only [Fintype.sum_option,piece,twin_real,mul_self_sqrt h,layer,seam,Finset.smul_sum]

theorem layer_pow {x : ℝ} (h : 0 ≤ x) (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (U : ∀ a : Side P, W → COp a.state),
      ∀ a b, layer x a b ^ n = ∑ w, twin (U a w) (U b w) := by
  induction n with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ _ => 1,fun a b => ?_⟩
    simp [twin_id]
  | succ n ih =>
    obtain ⟨W,inst,U,e⟩ := ih
    refine ⟨W × Option P,inferInstance,fun a w => U a w.1 * piece x a w.2,fun a b => ?_⟩
    rw [pow_succ,e,layer_sum h,Finset.sum_mul_sum,Fintype.sum_prod_type]
    simp only [twin_mul]

theorem layer_deriv (a b : Side P) : HasDerivAt (fun x => layer x a b) (join a b) 0 := by
  have l (A : COp (a.state × b.state)) :
      HasDerivAt (fun x : ℝ => 1+x • A) A 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const A).const_add 1
  simp_rw [layer,local_mul]
  simpa [join] using! ((l (twin a.bulk 1)).mul (l (twin 1 b.bulk))).add
    ((hasDerivAt_id' (0:ℝ)).smul_const (seam a b))

theorem layer_limit (a b : Side P) :
    Tendsto (fun n => layer (Product.step n) a b ^ n) atTop (𝓝 (NormedSpace.exp (join a b))) :=
  Product.limit (layer_deriv a b) (by simp [layer,twin_id])

end Fold
end HH
