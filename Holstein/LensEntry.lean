module

public import Holstein.LensBit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}
open Z8
variable {X : Type} [Fintype X] [DecidableEq X] {m K : ℕ}
    {i j : Sites d L} {s t : Basis (Index d m L) K}

omit [NeZero L] in
theorem expand (i j : Sites d L) (s t : Basis (Index d m L) K) :
    transferPair m K i j s t = (2*size (Fin m))⁻¹^2 *
      ∑ x : Site (Fin m), ∑ y : Site (Fin m), atomic K i j x y s t := by
  simp only [transferPair,dropPair,transpose_smul,transpose_sum,Matrix.smul_mul,Matrix.mul_smul,
    Finset.sum_mul,Finset.mul_sum,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,sq,mul_assoc]
  rw [sum_comm]
  rfl

omit [NeZero L] in
theorem filter_entry (e : i ≠ j) (a b : Site (Fin m)) :
    (changes s t i a * changes s t j b) * transferPair m K i j s t =
      (2*size (Fin m))⁻¹^2 * atomic K i j a b s t := by
  rw [expand,mul_left_comm]
  simp only [Finset.mul_sum,isolate e]
  simp [ite_and]

variable (S : Trial ρ₀) (p q : Basis (Index d S.m L) S.K)

omit [NeZero L] in
theorem two_test (e : i ≠ j) (α β : Pick S.m) :
    test S (listen i j α β) p q =
      gate α S.t (cellAt p i) (cellAt q i) * gate β S.t (cellAt p j) (cellAt q j) := by
  rw [test,← prod_subset (subset_univ {i,j}),prod_insert (by simpa using e),prod_singleton]
  · simp [listen,e.symm]
  intro l _ f
  simp at f
  rw [listen,ite_eq_right f.1,ite_eq_right f.2,gate]

omit [NeZero L] in
theorem diff_test (e : i ≠ j) (x y : Site (Fin S.m)) :
    test S (listen i j (some x) (some y)) p q - test S (listen i j (some x) none) p q -
      test S (listen i j none (some y)) p q + test S (listen i j none none) p q =
      S.t^2 * (changes p q i x * changes p q j y) := by
  simp only [two_test S p q e,gate,changes]
  split_ifs <;> ring

end Lens
end HH
