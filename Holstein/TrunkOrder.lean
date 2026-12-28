module

public import Holstein.TrunkOutput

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
variable {N N' : Finset (Sites d L) → Prop} {p q : List (Finset (Sites d L))}
variable [NeZero L]

theorem Scan.level (h : Scan b μ N X p Y)
    (a : ∀ C, Ready b μ N X C → r ≤ rank b μ C) :
    ∀ C ∈ p, r ≤ rank b μ C := by
  induction h with
  | done => simp
  | next u _ ih =>
    have g := a _ u.is.toReady
    intro C e
    rcases List.mem_cons.mp e with rfl|j
    · exact g
    exact ih (fun D f => le_of_not_gt fun t =>
      t.not_ge (a _ (u.is.toReady.later f (t.le.trans g)))) _ j

def precedes (b : ℕ) (μ : Sites d L → ℕ) (A B : Finset (Sites d L)) :=
  rank b μ A ≤ rank b μ B ∧ Disjoint A B ∧
    ∀ x ∈ A, ∀ y ∈ B, 4*outer (rank b μ A) < sep x y

theorem First.before (h : First b μ N X A) (r : Scan b μ N (X \ A) p Y)
    (g : B ∈ p) : precedes b μ A B := by
  have y := (r.output g).1
  refine ⟨r.level (fun C f => le_of_not_gt fun t =>
    t.not_ge (h.low _ (h.toReady.later f t.le))) _ g,
    disjoint_left.mpr (fun _ i j => (mem_sdiff.mp (y j)).2 i),?_⟩
  intro x i z j
  exact h.gap x i z (mem_sdiff.mp (y j)).1 (mem_sdiff.mp (y j)).2

theorem Scan.order (h : Scan b μ N X p Y) : p.Pairwise (precedes b μ) := by
  induction h with
  | done => exact List.Pairwise.nil
  | next u r ih => exact List.pairwise_cons.mpr ⟨fun _ j => u.is.before r j,ih⟩

theorem Scan.nodup (h : Scan b μ N X p Y) : p.Nodup := by
  induction h with
  | done => exact List.nodup_nil
  | next u r ih =>
    refine List.nodup_cons.mpr ⟨fun e => ?_,ih⟩
    obtain ⟨x,i⟩ := u.is.live
    exact disjoint_left.mp (u.is.before r e).2.1 i i

end Trunk
end HH
