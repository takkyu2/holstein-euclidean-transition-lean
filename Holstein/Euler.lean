module

public import Holstein.EnergyC

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator
namespace HH
namespace Product

open Word Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {A B : COp I} {a b : ℝ}

theorem contraction (u : ∀ v, form A v ≤ 0) {t : ℝ} (h : 0 ≤ t) :
    UnitBound ((1+t^2*hs2 A)⁻¹ • (1 + t • A)) := by
  have r := hs_nn A
  intro v
  rw [smul_mulVec,add_mulVec,one_mulVec,smul_mulVec,squares_real,square_add]
  have i := mul_nonneg (sq_nonneg t) r
  have j : 0 < 1+t^2*hs2 A := by linarith
  rw [inv_pow,inv_mul_le_iff₀ (by positivity)]
  change squares v + _* form A v + _ ≤ _
  have k := sq_nn v
  linarith only [k,mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2*t by positivity) (u v),mul_le_mul_of_nonneg_left
    (form_sq A v) (sq_nonneg t),mul_nonneg i k,mul_nonneg (sq_nonneg (t^2 * hs2 A)) k]

theorem unit_pow (h : UnitBound A) (n : ℕ) : UnitBound (A^n) := by
  induction n with
  | zero => simpa using (unit_id (I:=I))
  | succ n ih => rw [pow_succ];exact ih.mul h

omit [DecidableEq I] in
theorem closed_unit {f : ℕ → COp I} (h : ∀ n, UnitBound (f n)) (e : Tendsto f atTop (𝓝 A)) :
    UnitBound A := by
  intro v
  have c : Continuous (fun a : COp I => squares (a *ᵥ v)) := by
    unfold squares mulVec dotProduct
    fun_prop
  exact le_of_tendsto ((c.tendsto _).comp e) (Eventually.of_forall fun n => h n v)

theorem dissipative [Nonempty I] (u : ∀ v, form A v ≤ 0) :
    UnitBound (NormedSpace.exp A) := by
  let f := fun t : ℝ => (1+t^2*hs2 A)⁻¹ • (1 + t • A)
  have p : HasDerivAt (fun t : ℝ => (1+t^2*hs2 A)⁻¹) 0 0 := by
    have e := (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (hs2 A)).const_add 1
    have i := e.inv (by norm_num)
    simp at i
    exact i
  have q : HasDerivAt f A 0 := by
    have g := p.smul (((hasDerivAt_id' (0:ℝ)).smul_const A).const_add 1)
    simp at g
    exact g
  exact closed_unit (fun n => unit_pow (contraction u (t:=step n)
    (by unfold step; positivity)) n) (limit q (by simp [f]))

end Product
end HH
