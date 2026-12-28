module

public import Holstein.JoinRelabel

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lock

open Word Matrix Phase Port Bundle Transition Relay Sew Join

variable {I J M Y : Type} [Zero M] {p : I → ℝ} {q : J → ℝ} {b : Bool}


def Sign (p : I → ℝ) := ∀ i, p i * p i = 1

def Grade (p : I → ℝ) (b : Bool) (A : Matrix I I M) :=
  ∀ i j, A i j ≠ 0 → p i = sign b * p j

theorem Sign.dichotomy (h : Sign p) (i : I) : p i = 1 ∨ p i = -1 := by
  have a := h i
  rw [← sq,← one_pow 2] at a
  exact sq_eq_sq_iff_eq_or_eq_neg.mp a

theorem diag_grade [DecidableEq I] (p : I → ℝ) (d : I → M) :
    Grade p false (diagonal d) := by
  intro i j h
  by_cases e : i=j
  · simp [sign,e]
  simp [e] at h

theorem id_grade [DecidableEq I] (p : I → ℝ) :
    Grade p false (1:Op I) := by rw [← diagonal_one];exact diag_grade _ _

theorem Grade.add {A B : Op I} (h : Grade p b A) (k : Grade p b B) : Grade p b (A+B) := by
  intro i j u
  by_cases v : A i j = 0
  · exact k i j (by simpa [v] using u)
  exact h i j v

theorem Grade.sub {A B : Op I} (h : Grade p b A) (k : Grade p b B) : Grade p b (A-B) := by
  intro i j u
  by_cases v : A i j = 0
  · exact k i j (by simpa [v] using u)
  exact h i j v

theorem Grade.scale {A : Op I} (h : Grade p b A) (r : ℝ) : Grade p b (r • A) := by
  intro i j u
  exact h i j (right_ne_zero_of_mul u)

theorem grade_sum {A : Y → Op I} (s : Finset Y) (h : ∀ x ∈ s, Grade p b (A x)) :
    Grade p b (∑ x ∈ s, A x) := by
  intro i j u
  rw [Matrix.sum_apply] at u
  obtain ⟨x,v,w⟩ := exists_ne_zero_of_sum_ne_zero u
  exact h x v i j w

end Lock
end HH
