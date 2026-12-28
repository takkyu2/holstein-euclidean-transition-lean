module

public import Holstein.DoubleEstimate
public import Holstein.FoldExceptions

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Needle

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard

variable {d L N : ℕ} [NeZero L] (v : d ≤ 3) (h : 3 ≤ L) (e : 600 ≤ L)
    (S : Trial ρ₀) (a : 2 ≤ d) (c : 1000000 ≤ S.D.c) (t : 0 < S.t)
open Period
variable {ε : ℝ} (u : Precise S ε)


def marks (S : Trial ρ₀) (x : Tri.Config d N L) (i : ℂ) (q : Roads d L → ℂ)
    (A : Finset (Sites d L)) :=
  share (streets d L) A S (Period.styleU S.D i ∘ x) q

def cost (D : Book ρ₀) (j : ℕ) := Fold.toll (background D) (Fold.margin D.c) j

include v h e a c t u

theorem mixed (x : Tri.Config d N L) (i : ℂ) (k : i ∈ Fold.tube S.D.c)
    (q : Roads d L → ℂ) (z : ∀ j, ‖q j‖ ≤ 1/2) (U : Finset (Sites d L))
    (small : U.card ≤ 4) (m : ∀ j, q j ≠ 0 → (streets d L j).1 ∈ U ∧ (streets d L j).2 ∈ U)
    (C : Finset (Sites d L)) :
    ‖mob (marks S x i q) C‖ ≤ cost S.D U.card * Fold.margin S.D.c ^ C.card := by
  obtain ⟨s₀,b,R,l,p,g,clear⟩ := Seam.pick v e (C \ U) U small
  have s := l.trans sdiff_subset
  have y : C.card ≤ 196 * R.card + U.card :=
    (by have := card_le_card (show C ⊆ (C \ U) ∪ U by intro j a;simp;tauto)
        have := card_union_le (C \ U) U;omega)
  apply Fold.except _ s y (Fold.margin_pos c)
    ((Fold.margin_le c).trans (by norm_num [Net.dilute])) (bg_ge _)
  intro A w
  let M := Shard.cut v e p C
  have n : M.Outside q := by
    intro j d
    by_contra r
    obtain ⟨α,β⟩ := m j r
    rcases internal s₀ b R j d with k|k
    · rcases (mem_touch ..).mp k with t|t
      · exact (mem_sdiff.mp (l t)).2 α
      exact (mem_sdiff.mp (l t)).2 β
    exact Seam.far (clear _ α) (Seam.endpoints (x:=j.1) (i:=j.2) e k).1
  refine M.paid A S _ u.toAccurate (street_neat d h) (in_radius S x k)
    (Shard.good v e p a s) t (touch_size v) rfl s w u.error q z n ?_
  intro j l'
  by_contra r
  exact (mem_sdiff.mp (l l')).2 (m j r).1

end Needle
end HH
