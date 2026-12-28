module

public import Holstein.SplitUpper

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Schur

open Word Matrix Flow Heat

variable {A Y : Type} {I : A → Type} [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    [Fintype Y] [DecidableEq Y] {l : Filter A}
    {L : ∀ a, Layer (I a) Y} {t : A → ℝ} {D b M : ℝ} {H : Op Y}


def boundZ (L : ∀ a : A, Layer (I a) Y) (t : A → ℝ) (D M b : ℝ) (a : A) :=
  exp (price D (t a) b) * (sumZ (effective (L a)) b + exp (-(b/t a/4))*M)

def measured (L : ∀ a : A, Layer (I a) Y) (t : A → ℝ) (b : ℝ) (a : A) :=
  sumZ (hamAt (L a) (t a)) (b/(t a)^2)

theorem zlim [Nonempty Y] {F : A → Op Y} (p : ∀ a, (F a)ᵀ = F a) (h : Hᵀ = H)
    (g : Tendsto F l (𝓝 H)) (b : ℝ) :
    Tendsto (fun a => sumZ (F a) b) l (𝓝 (sumZ H b)) := by
  let f := fun U : Op Y => (trace (NormedSpace.exp ((-b) • complexify U))).re
  have c : Continuous f := by
    have d : Continuous (fun U : Op Y => complexify U) := by
      unfold complexify
      fun_prop
    have y : Differentiable ℂ (NormedSpace.exp : COp Y → COp Y) :=
      fun x => (NormedSpace.exp_analytic (𝕂:=ℂ) x).differentiableAt
    have e := y.continuous.comp (d.const_smul (-b))
    exact Complex.continuous_re.comp ((traceLinearMap Y ℂ ℂ).toContinuousLinearMap.continuous.comp e)
  have u (U : Op Y) (s : Uᵀ = U) : f U = sumZ U b := by
    unfold f
    rw [Product.spectral_heat s,cTrace,Complex.ofReal_re,Macro.kernel_trace s]
    rfl
  rw [← u H h]
  exact ((c.tendsto _).comp g).congr (fun a => u _ (p a))

theorem temp (u : Tendsto t l (𝓝[>] 0)) (q : 0 < b) :
    Tendsto (fun a => b / t a) l atTop := by
  simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp u).const_mul_atTop q

end Schur
end HH
