module

public import Holstein.Visited

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

variable {X : Type} [DecidableEq X]
variable (N : X → Finset X) {u v a : X} {n b : ℕ} {H A : Finset X}

def Grows (H : Finset X) : Prop :=
  ∀ A ⊆ H, A.Nonempty → A ≠ H → ∃ u ∈ A, ∃ v ∈ H, v ∉ A ∧ v ∈ N u ∧ u ∈ N v

theorem tour_part {s : X} (h : Grows N H) (p : s ∈ H) (l : n < H.card) :
    ∃ A ∈ walks N (2*n) s, A ⊆ H ∧ s ∈ A ∧ A.card = n+1 := by
  induction n with
  | zero =>
    refine ⟨{s},by simp [walks],by simpa using p,mem_singleton_self _,by simp⟩
  | succ n ih =>
    obtain ⟨A,k,q,t,c⟩ := ih (by omega)
    obtain ⟨u,b,v,e,r,m,w⟩ := h A q ⟨s,t⟩ (by intro g;rw [g] at c;omega)
    refine ⟨insert v A,?_,insert_subset e q,mem_insert_of_mem t,?_⟩
    · rw [Nat.mul_succ];exact excursion N k b m w
    rw [card_insert_of_notMem r,c]

theorem tour {s : X} (h : Grows N H) (p : s ∈ H) :
    H ∈ walks N (2*(H.card-1)) s := by
  have l := card_pos.mpr (show H.Nonempty from ⟨s,p⟩)
  obtain ⟨A,g,b,_,u⟩ := tour_part N h p (show H.card-1 < H.card by omega)
  rwa [eq_of_subset_of_card_le b (by omega)] at g

def rooted (D : Finset X) (k : ℕ) :=
  D.biUnion fun x => walks N (2*(k-1)) x

theorem rooted_bound (deg : ∀ v, (N v).card ≤ b) (D : Finset X) (k : ℕ) :
    (rooted N D k).card ≤ D.card * b^(2*(k-1)) := by
  refine card_biUnion_le.trans ?_
  exact (sum_le_sum fun i _ => walk_bound N deg _ i).trans_eq
    (by rw [sum_const,smul_eq_mul])

end Wall
end HH
