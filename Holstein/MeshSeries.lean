module

public import Holstein.MeshCompare

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Mesh

open Word Matrix

variable {A : Type} {l : Filter A} {I : A → Type} [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] {h a f : ∀ i, COp (I i)} {C B : ℝ} {z w : ℂ}


def limits (l : Filter A) (h a f : ∀ i, COp (I i)) (z w : ℂ) :=
  ∀ k : ℕ, ∀ δ > 0, ∀ ε > 0, ∀ᶠ i in l, ∀ q : List ℝ, q.length = k → legal q → δ ≤ initial q →
    ‖moment (h i) (a i) (f i) q - z*w^k‖ ≤ ε

theorem longer {i : A} (p : control (h i) (a i) (f i) z w 0 C B)
    (c : 0 ≤ C) (b : 1 ≤ B) :
    control (h i) (a i) (f i) z w 0 C (2*B) := by
  intro q e r
  exact (p q e r).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (by linarith) _) c)

theorem small (p : limits l h a f z w)
    (u : ∀ᶠ i in l, control (h i) (a i) (f i) z w 0 C B)
    (b : 1 ≤ B) {δ ε : ℝ} (j : 0 < δ) (v : 0 < ε) :
    ∀ᶠ i in l, control (h i) (a i) (f i) z w δ ε (2*B) := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (C/ε) (by norm_num : (1:ℝ) < 2)
  have k : ∀ᶠ i in l, ∀ n : Fin N, ∀ q : List ℝ, q.length = n.val → legal q →
      δ ≤ initial q → ‖moment (h i) (a i) (f i) q-z*w^n.val‖ ≤ ε :=
    eventually_all.mpr fun n => p n.val δ j ε v
  filter_upwards [k,u] with i t s q eq jq
  by_cases e : q.length < N
  · exact (t ⟨_,e⟩ _ rfl eq jq).trans
      (le_mul_of_one_le_right v.le (one_le_pow₀ (by linarith)))
  refine (s q eq (j.le.trans jq)).trans ?_
  rw [mul_pow,← mul_assoc]
  have z := hN.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_of_not_gt e))
  rw [div_lt_iff₀' v] at z
  exact mul_le_mul_of_nonneg_right z.le (pow_nonneg (by linarith) _)

end Mesh
end HH
