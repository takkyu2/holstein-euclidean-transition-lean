module

public import Holstein.SewSwitch

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sew

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle Transition Relay

variable {I R : Type} [Fintype I] [DecidableEq I] [CommSemiring R]


omit [Fintype I] [DecidableEq I] in
theorem twist_sub (p : I → ℝ) (A B : Op I) :
    twist p (A-B) = twist p A - twist p B := by
  ext i j;simp only [twist_at,Matrix.sub_apply,mul_sub]

omit [Fintype I] [DecidableEq I] in
theorem twist_add (p : I → R) (A B : Matrix I I R) :
    twist p (A+B) = twist p A + twist p B := by
  ext i j;simp only [twist_at,Matrix.add_apply,mul_add]

def twistIso {p : I → ℂ} (h : ∀ i, p i * p i = 1) : COp I →+* COp I where
  toFun := twist p
  map_mul' := twist_mul h
  map_add' := twist_add p
  map_one' := by
    change twist p (1 : COp I) = 1
    ext i j
    simp only [twist_at,Matrix.one_apply]
    split
    · next e => rw [e,h,mul_one]
    rw [mul_zero]
  map_zero' := by ext i j;simp [twist_at]

theorem twist_exp {p : I → ℂ} (h : ∀ i, p i * p i = 1) (A : COp I) :
    twist p (NormedSpace.exp A) = NormedSpace.exp (twist p A) := by
  refine NormedSpace.map_exp (twistIso h) ?_ _
  let f : COp I →ₗ[ℂ] COp I :=
    { toFun := twist p, map_add' := twist_add _, map_smul' := twist_scalar _ }
  exact f.continuous_of_finiteDimensional

theorem twist_trace {p : I → ℂ} (h : ∀ i, p i * p i = 1) (F A : COp I) :
    trace (twist p F * NormedSpace.exp (twist p A)) = trace (F * NormedSpace.exp A) := by
  rw [← twist_exp h,← twist_mul h]
  simp only [trace,diag_apply,twist_at,h,one_mul]

theorem heat_equiv {p : I → ℝ} (h : ∀ i, p i * p i = 1) {F : COp I}
    (q : ∀ i j, F i j ≠ 0 → p i = p j) (H : Op I) (z : ℝ) :
    trace (F * NormedSpace.exp (z • complexify (twist p H))) =
      trace (F * NormedSpace.exp (z • complexify H)) := by
  let P (i : I) := (p i : ℂ)
  have d (i : I) : P i * P i = 1 := by simp [P,← Complex.ofReal_mul,h]
  have c := twist_trace d F (z • complexify H)
  have u : twist P (z • complexify H) = z • complexify (twist p H) := by
    ext i j
    simp only [twist_at,Matrix.smul_apply,complexify,map_apply,Complex.ofReal_mul,P,
      Complex.real_smul]
    ring
  rwa [twist_fixed d (fun i j e => congrArg Complex.ofReal (q i j e)),u] at c

end Sew
end HH
