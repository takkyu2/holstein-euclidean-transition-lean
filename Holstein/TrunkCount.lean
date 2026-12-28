module

public import Holstein.TrunkSize
public import Holstein.TrunkBill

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
variable [NeZero L]

theorem atlas_size (t : d ≤ 3) (x : Sites d L) (n : ℕ) :
    (atlas x n).card ≤ 2^(4096*n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [atlas_zero]
    | succ n =>
      refine (card_le_card (atlas_next x n)).trans (card_biUnion_le.trans
        (le_trans ?_ (dyad n (m:=4096*(n+1)) (by omega))))
      refine sum_le_sum fun r b => (tally _ t r).trans ?_
      have u := mem_range.mp b
      refine (Nat.mul_le_mul_right _ (ih (n-r) (by omega))).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

open scoped Classical in
def ticket (x : Sites d L) (A : Finset (Sites d L)) :=
  sInf {n | (x,A) ∈ atlas x n}

omit [NeZero L] in
theorem ticket_le (g : Walk x x X m r) : ticket x X ≤ m+r :=
  Nat.sInf_le (s:={n | (x,X) ∈ atlas x n}) (atlas_iff.mpr ⟨m,r,g,le_rfl⟩)

theorem Fuel.ticket (g : Fuel b μ X w) (h : x ∈ X) :
    (ticket x X : ℝ)+4*rank b μ X ≤ labor b μ X + 2*(X.card:ℝ) + ∑ z, w z := by
  obtain ⟨m,r,t,a,c⟩ := g.walk h
  have j := (Nat.cast_le (α:=ℝ)).mpr (ticket_le t)
  have e := congrArg (Nat.cast (R:=ℝ)) a
  push_cast at j e c
  linarith only [j,e,c]

end Trunk
end HH
