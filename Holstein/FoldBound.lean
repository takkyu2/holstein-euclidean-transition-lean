module

public import Holstein.FoldGram

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Fold

open Word Matrix

variable {P I J : Type} [Fintype P] [Fintype I] [Fintype J]
    (a : I → Side P) (b : J → Side P) (u : I → ℂ) (v : J → ℂ)

theorem bi_limit :
    Tendsto (fun n => bilinear (glued n) a b u v) atTop (𝓝 (bilinear pairTrace a b u v)) :=
  tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
    (transfer (a i) (b j)).const_mul _

theorem bi_positive :
    0 ≤ (bilinear pairTrace a a u u).re := by
  apply ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (bi_limit a a u u))
  filter_upwards with n
  obtain ⟨W,_,f,h⟩ := features (P:=P) n
  change 0 ≤ (bilinear (glued n) a a u u).re
  rw [funext fun x => funext (h x),superpose,inner_diag]
  exact Product.sq_nn _

/-- Schwarz across a cut, including complex linear combinations of
different internal wirings, insertions and even different state spaces. -/
theorem cut_schwarz :
    ‖bilinear pairTrace a b u v‖^2 ≤
      (bilinear pairTrace a a u u).re * (bilinear pairTrace b b v v).re := by
  refine le_of_tendsto_of_tendsto ((bi_limit a b u v).norm.pow 2)
    (((Complex.continuous_re.tendsto _).comp (bi_limit a a u u)).mul
      ((Complex.continuous_re.tendsto _).comp (bi_limit b b v v))) ?_
  filter_upwards with n
  obtain ⟨W,_,f,h⟩ := features (P:=P) n
  change ‖bilinear (glued n) a b u v‖^2 ≤
    (bilinear (glued n) a a u u).re * (bilinear (glued n) b b v v).re
  rw [funext fun x => funext (h x),superpose,superpose,superpose,inner_diag,inner_diag]
  exact Product.inner_sq _ _

theorem cut_norm :
    ‖bilinear pairTrace a b u v‖^2 ≤
      ‖bilinear pairTrace a a u u‖ * ‖bilinear pairTrace b b v v‖ :=
  (cut_schwarz a b u v).trans (mul_le_mul (Complex.re_le_norm _) (Complex.re_le_norm _)
    (bi_positive b v) (norm_nonneg _))

end Fold
end HH
