module

public import Holstein.BloomStep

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

theorem blend_rec (h : G.Light w) (l : G.Light u) (A : Finset V) (i : V) :
    G.blend w u A A = G.blend w u (A.erase i) (A.erase i) + ∑ C ∈ G.clan i A,
      (w C + u C) * G.blend w u (A \ G.halo C) (A \ G.halo C) := by
  rw [G.blend_step h u A A i,G.blend_swap w u (A.erase i) A,G.blend_step l w A (A.erase i) i,
    G.blend_swap u w (A.erase i) (A.erase i),add_assoc,← sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun C t => ?_)
  rw [G.after_erase t,G.blend_swap u w,add_mul,add_comm]

theorem blend_sum (h : G.Light w) (l : G.Light u) (v : G.Light t)
    (b : ∀ C, C.Nonempty → G.linked C → w C + u C = t C) (A : Finset V) :
    G.blend w u A A = partition t A := by
  induction num : A.card using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    rcases A.eq_empty_or_nonempty with rfl|⟨i,g⟩
    · rw [G.blend_zero h.vac l.vac];simp [partition,v.vac]
    have p : (A.erase i).card < n := (card_erase_lt_of_mem g).trans_eq num
    rw [G.blend_rec h l A i,G.recurrence v A i,ih _ p _ rfl]
    refine congrArg (_ + ·) (sum_congr rfl fun C f => ?_)
    obtain ⟨a,r,-⟩ := G.mem_clan.mp f
    rw [b C ⟨i,a⟩ r,ih _ ((card_le_card (G.partial_subset f)).trans_lt p) _ rfl]

end Gas.Net
end HH
