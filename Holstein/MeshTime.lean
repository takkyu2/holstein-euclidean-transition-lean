module

public import Holstein.BandLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Mesh

open Word Matrix

/-- Positive time gaps before successive letters. The unused time
can be zero and is inserted at the end. -/
def legal (q : List ℝ) := q.sum ≤ 1 ∧ ∀ r ∈ q, 0 < r
def initial : List ℝ → ℝ
  | [] => 1
  | t::_ => t

def waiting (q : List ℝ) (x : ℝ) := match q with
  | [] => x
  | t::_ => t

def fits (q : List ℝ) (x dt : ℝ) (n : ℕ) :=
  (∀ r ∈ q, 0 < r) ∧ 0 ≤ x ∧ q.sum+x+n*dt = 1

variable {q : List ℝ} {δ x s : ℝ} {n : ℕ}

theorem fits.empty (n : ℕ) (g : 0 < n) : fits [] 0 (Product.step n) n := by
  simp [fits,Product.step,mul_inv_cancel₀ (show (n:ℝ) ≠ 0 by positivity)]

theorem fits.endpoints (a : fits q x s 0) : legal q ∧ x = 1-q.sum := by
  obtain ⟨h,k,e⟩ := a
  simp only [Nat.cast_zero,zero_mul,add_zero] at e
  exact ⟨⟨by linarith,h⟩,by linarith⟩

theorem fits.skip (a : fits q x s (n+1)) (p : 0 < s) :
    fits q (x+s) s n := by
  refine ⟨a.1,add_nonneg a.2.1 p.le,?_⟩
  rw [← a.2.2,Nat.cast_succ];ring

theorem fits.emit (a : fits q x s (n+1)) (p : 0 < s) :
    fits (q ++ [x+s]) 0 s n := by
  refine ⟨fun r e => ?_,le_rfl,?_⟩
  · rcases List.mem_append.mp e with i|i
    · exact a.1 _ i
    · rw [List.mem_singleton.mp i];exact add_pos_of_nonneg_of_pos a.2.1 p
  · simpa only [List.sum_append,List.sum_singleton,add_zero] using (a.skip p).2.2

theorem waited (q : List ℝ) (x : ℝ) (p : 0 ≤ s) :
    waiting q x ≤ waiting q (x+s) ∧ waiting q x ≤ waiting (q ++ [x+s]) 0 := by
  cases q <;> simp [waiting,p]

theorem at_stop (a : fits q x s 0) : waiting q x = initial q := by
  cases q with
  | nil => simpa [waiting,initial] using a.endpoints.2
  | cons => rfl

theorem waited_zero (a : fits q x s n) : 0 ≤ waiting q x := by
  cases q with
  | nil => exact a.2.1
  | cons => exact (a.1 _ (List.mem_cons_self ..)).le

end Mesh
end HH
