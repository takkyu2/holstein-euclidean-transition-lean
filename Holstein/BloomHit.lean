module

public import Holstein.BloomToken

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Gas.Net

open Wall
variable {V : Type} [DecidableEq V] (G : Net V)
    {A B C D : Finset V} {i j : V} {w u t : Finset V → ℝ} {p r : ℝ}
open scoped Classical
variable [Fintype V]

def hit (p : ℝ) (w : Finset V → ℝ) (A B Q : Finset V) :=
  if B ⊆ Q then G.voucher p w A Q else 0

def tail (p : ℝ) (w : Finset V → ℝ) (A B : Finset V) :=
  ∑ Q ∈ A.powerset, G.hit p w A B Q

theorem tail_step (k : i ∈ B) :
    G.tail p w A B = ∑ C ∈ G.clan i A, ∑ D ∈ (A \ G.halo C).powerset,
      G.hit p w A B (C ∪ D) := by
  have e : G.tail p w A B = ∑ Q ∈ A.powerset with i ∈ Q, G.hit p w A B Q := by
    rw [sum_filter,tail]
    refine sum_congr rfl fun Q _ => ?_
    split
    · rfl
    next m => exact ite_eq_right fun l => m (l k)
  rw [e,← G.sum_parts i A,choices,sum_sigma];rfl

variable {G} (h : G.Seed p w)
include h

theorem Seed.hit_pos (A B Q : Finset V) : 0 ≤ G.hit p w A B Q := by
  unfold hit
  split
  · exact h.nonneg _ _
  exact le_rfl

theorem Seed.empty (A : Finset V) : G.tail p w A ∅ = partition w A := by
  simpa only [tail,hit,empty_subset,ite_true] using h.sum A

end Gas.Net
end HH
