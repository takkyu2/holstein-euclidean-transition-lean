module

public import Holstein.GroveErase

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r s D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}

def dimBox (n : ℕ) : ℕ := 2^(780*n)
def mass (μ : Sites d L → ℕ) (A : Finset (Sites d L)) := ∑ x ∈ A, μ x

def Fits (b : ℕ) (μ : Sites d L → ℕ) (A : Finset (Sites d L)) (n : ℕ) :=
  (∀ x ∈ A, ∀ y ∈ A, sep x y ≤ dimBox n) ∧
  ∃ t : ℕ, mass μ A ≤ 2^t ∧ 64*(b+t+1) ≤ n

theorem dim_up (h : m ≤ n) : dimBox m ≤ dimBox n :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)

theorem dim_inner (n : ℕ) : dimBox n ≤ innerR n :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem dim_outer (n : ℕ) : dimBox n ≤ outer n := (dim_inner n).trans (outer_ge n)

theorem fit_exists (b : ℕ) (μ : Sites d L → ℕ) (A : Finset (Sites d L)) :
    ∃ n, Fits b μ A n := by
  refine ⟨L+64*(b+mass μ A+1),fun x _ y _ => ?_,mass μ A,(Nat.lt_two_pow_self).le,by omega⟩
  have t := Nat.lt_two_pow_self (n:=L)
  exact (sep_bound x y).trans (t.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))

open scoped Classical in
def rank (b : ℕ) (μ : Sites d L → ℕ) (A : Finset (Sites d L)) :=
  Nat.find (fit_exists b μ A)

theorem rank_ok (b : ℕ) (μ : Sites d L → ℕ) (A : Finset (Sites d L)) :
    Fits b μ A (rank b μ A) := by
  classical
  exact Nat.find_spec (fit_exists b μ A)

theorem rank_le (h : Fits b μ A n) : rank b μ A ≤ n := by
  classical
  exact Nat.find_min' (fit_exists b μ A) h

theorem rank_pos (b : ℕ) (μ : Sites d L → ℕ) (A : Finset (Sites d L)) :
    0 < rank b μ A := by
  obtain ⟨_,_,e⟩ := (rank_ok b μ A).2
  omega

end Trunk
end HH
