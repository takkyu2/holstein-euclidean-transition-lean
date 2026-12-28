module

public import Holstein.LockGrade

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lock

open Word Matrix Phase Port Bundle Transition Relay Sew Join

variable {I J M Y : Type} [Zero M] {p : I → ℝ} {q : J → ℝ} {b : Bool}


theorem Grade.T {A : Op I} (h : Grade p b A) : Grade p b Aᵀ := by
  intro i j u
  rw [h j i u,← mul_assoc,sign_mul,one_mul]

theorem Grade.mul [Fintype I] {A B : Op I} {d : Bool} (h : Grade p b A) (k : Grade p d B) :
    Grade p (xor b d) (A*B) := by
  intro i j u
  rw [Matrix.mul_apply] at u
  obtain ⟨z,_,g⟩ := exists_ne_zero_of_sum_ne_zero u
  rw [h _ _ (left_ne_zero_of_mul g),k _ _ (right_ne_zero_of_mul g)]
  cases b <;> cases d <;> simp [sign]

theorem Grade.tensor {A : Op I} {B : Op J} {d : Bool} (h : Grade p b A) (k : Grade q d B) :
    Grade (diagPair p q) (xor b d) (HH.tensor A B) := by
  intro i j u
  rw [diagPair,diagPair,h _ _ (left_ne_zero_of_mul u),k _ _ (right_ne_zero_of_mul u)]
  cases b <;> cases d <;> simp [sign]

theorem Grade.one {A : Matrix I I M} (h : Grade p b A) {N : Type} [Zero N]
    {B : Matrix (I × J) (I × J) N}
    (v : ∀ i j, B i j ≠ 0 → A i.1 j.1 ≠ 0) :
    Grade (fun x : I × J => p x.1) b B :=
  fun i j u => h _ _ (v i j u)

theorem Grade.first {A : Op I} (h : Grade p b A) (B : Op J) :
    Grade (fun x : I × J => p x.1) b (HH.tensor A B) :=
  h.one fun _ _ v => left_ne_zero_of_mul v

theorem Grade.keep {A : Matrix I I M} (h : Grade p false A) {i j : I} (u : A i j ≠ 0) :
    p i = p j := by simpa [sign] using h i j u

theorem Grade.neg {A : Matrix I I M} (h : Grade p true A) {i j : I} (u : A i j ≠ 0) :
    p i = -p j := by simpa [sign] using h i j u

end Lock
end HH
