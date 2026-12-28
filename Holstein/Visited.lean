module

public import Holstein.Anchor

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

variable {X : Type} [DecidableEq X]
variable (N : X → Finset X) {u v a : X} {n b : ℕ} {H A : Finset X}

/-- All possible ranges of n-step walks, including their starting vertex. -/
def walks : ℕ → X → Finset (Finset X)
  | 0, x => {{x}}
  | n+1, x => (N x).biUnion fun y => (walks n y).image (insert x)

theorem step_walk {x y : X} (k : y ∈ N x) (l : A ∈ walks N n y) :
    insert x A ∈ walks N (n+1) x := by
  rw [walks]
  exact mem_biUnion.mpr ⟨y,k,mem_image.mpr ⟨A,l,rfl⟩⟩

theorem excursion {s : X} (l : A ∈ walks N n s) (h : u ∈ A)
    (p : v ∈ N u) (q : u ∈ N v) :
    insert v A ∈ walks N (n+2) s := by
  induction n generalizing s A with
  | zero =>
    simp only [walks,mem_singleton] at l
    subst A
    obtain rfl := mem_singleton.mp h
    simpa using step_walk N p (step_walk N q
      (show ({u} : Finset X) ∈ walks N 0 u by simp [walks]))
  | succ n ih =>
    by_cases e : u = s
    · subst s
      have k : insert u (insert v A) = insert v A := insert_eq_of_mem (mem_insert_of_mem h)
      rw [← k]
      exact step_walk N p (step_walk N q l)
    rw [walks] at l
    obtain ⟨y,r,w⟩ := mem_biUnion.mp l
    obtain ⟨C,k,rfl⟩ := mem_image.mp w
    rw [insert_comm]
    exact step_walk N r (ih k ((mem_insert.mp h).resolve_left e))

theorem walk_bound (deg : ∀ v, (N v).card ≤ b) (n : ℕ) (s : X) :
    (walks N n s).card ≤ b^n := by
  induction n generalizing s with
  | zero => simp [walks]
  | succ n ih =>
    rw [walks]
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum fun i _ => card_image_le.trans (ih i)).trans ?_
    rw [sum_const,smul_eq_mul,pow_succ']
    exact Nat.mul_le_mul_right _ (deg _)

end Wall
end HH
