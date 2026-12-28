module

public import Holstein.LensCentral

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}
variable [NeZero N] [NeZero S.m] {b : ℝ} {P : Wall.Dist (Tri.Sample d N L)}
open Z8
open scoped Classical
variable {i j : Sites d L} {w u : Picks S (Sites d L)}

section
variable {X : Type} [Fintype X] (Q : Wall.Dist X) (E : X → Prop)

theorem residue (f : X → ℝ) (h : ∀ z, |f z| ≤ cap * Q.w z) :
    |∑ z, if E z then f z else 0| ≤ cap * Q.prob E := by
  rw [Dist.prob_formula,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  by_cases e : E z
  · simpa [e] using h z
  simp [e]

theorem compare (f g : X → ℝ) (σ : Equiv.Perm X)
    (h : ∀ z, |f z| ≤ cap * Q.w z) (k : ∀ z, |g z| ≤ cap * Q.w z)
    (u : ∀ z, E (σ z) ↔ E z) (r : ∀ z, ¬E z → f z = g (σ z)) :
    |∑ z, f z - ∑ z, g z| ≤ 2 * (cap * Q.prob E) := by
  have w : ∑ z, (if E z then 0 else f z) = ∑ z, (if E z then 0 else g z) := by
    refine Fintype.sum_equiv σ _ _ fun z => ?_
    rw [u]
    split
    · rfl
    exact r z ‹_›
  have l (a : X → ℝ) : ∑ z, a z = (∑ z, if E z then a z else 0) +
      (∑ z, if E z then 0 else a z) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun z _ => by split <;> simp
  rw [l f,l g,w,add_sub_add_right_eq_sub,two_mul]
  exact (abs_sub _ _).trans (add_le_add (residue Q E _ h) (residue Q E _ k))

end

def response (S : Trial ρ₀) [NeZero S.m] (v : ℝ) (w : Picks S (Sites d L))
    (i j : Sites d L) (N : ℕ) :=
  ∑ z : Tri.Sample d N L, packet S v w z * align i j z.1

def limited (w : Picks S (Sites d L)) (i j : Sites d L) :=
  ∀ l, l ≠ i → l ≠ j → w l = none

def fade (i j : Sites d L) := 3*exp (-(sep i j:ℝ)/4)

omit [NeZero N] [NeZero S.m] in
theorem stays (c : d ≤ 3) (b r : ℝ) (z : Tri.Sample d N L) :
    onNet c b i j (Sheet.flipAt c b r j z) ↔ onNet c b i j z := by
  change Reach _ (troubled b (repaint r _ _) ∪ _) _ _ ↔ _
  rw [Sheet.trouble];rfl

end Lens
end HH
