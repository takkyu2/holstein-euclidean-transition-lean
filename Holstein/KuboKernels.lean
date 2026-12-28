module

public import Holstein.KuboCut
public import Holstein.Converges

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Kubo

open Heat Flow Matrix Word
variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}
    {A B : Op (Ion K)} {x y : Site X} {e : Edge X} {b : Bool}

def token (w : Edge X → ℝ) (t μ a d : ℝ) (K : ℕ) : ℂ :=
  ↑(trace (kernel (ham K w t μ) a *
    ((annihilate X K)ᵀ * (kernel (ham K w t μ) d * annihilate X K))))

theorem token_eq (w : Edge X → ℝ) (t μ a d : ℝ) (K : ℕ) :
    trace (complexify (kernel (ham K w t μ) a) * complexify (annihilate X K)ᵀ *
      (complexify (kernel (ham K w t μ) d) * complexify (annihilate X K))) =
      token w t μ a d K := by
  simp only [← cMul,cTrace,token,Matrix.mul_assoc]

theorem compress (w : Edge X → ℝ) (t μ a d : ℝ) (h : K ≤ L) :
    trace (complexify (pad (grow h) (kernel (ham K w t μ) a)) * complexify (annihilate X L)ᵀ *
      (complexify (pad (grow h) (kernel (ham K w t μ) d)) * complexify (annihilate X L))) =
      token w t μ a d K := by
  have u : (complexify (annihilate X L)).submatrix (grow h) (grow h) =
      complexify (annihilate X K) :=
    Matrix.ext fun i j => congrArg Complex.ofReal (same_annihilate h i j)
  have v : (complexify (annihilate X L)ᵀ).submatrix (grow h) (grow h) =
      complexify (annihilate X K)ᵀ :=
    Matrix.ext fun i j => congrArg Complex.ofReal (same_annihilate h j i)
  have y := restrict_trace (grow_inj (X:=X) h)
    (fun b : Bool => kernel (ham K w t μ) (if b then a else d))
    (fun b : Bool => if b then complexify (annihilate X L)ᵀ else complexify (annihilate X L))
    [true,false] (by simp)
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    Bool.false_eq_true,ite_false,ite_true,v,u,token_eq] using y

variable [Nonempty X] {a d : ℝ}

theorem token_limit (z : Budget w D) (t μ : ℝ) (p : 0 < a) (q : 0 < d) :
    ∃ c, Tendsto (token w t μ a d) atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  apply Word.cauchy
  intro i j h f
  have r := (close_kernels z t μ p h f).mul
    (Close.same fun x => qualify (annihilate_bound X (j x)).T)
  have l := (close_kernels z t μ q h f).mul
    (Close.same fun x => qualify (annihilate_bound X (j x)))
  simpa only [compress,token_eq] using (r.mul l).tends

end Kubo
end HH
