module

public import Holstein.TrunkRefine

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

theorem Scan.stable (h : Scan b μ N X p Y)
    (e : ∀ C ⊆ Y, N C ↔ N' C) (a : ∀ A ∈ p, ∀ C ⊆ A, N C ↔ N' C) :
    Scan b μ N' X p Y := by
  induction h with
  | done v =>
    refine Scan.done fun A j => ?_
    exact v _ ⟨j.sub,j.live,(e _ j.sub).mpr j.good,j.small,j.gap⟩
  | @next X A Y p u r ih =>
    have s := Scan.next u r
    have j : First b μ N X = First b μ N' X := by
      refine u.is.same fun C g i => ?_
      rcases s.refine g (fun B b => i.trans (s.level u.is.low _ b)) with t|⟨B,b,t⟩
      · exact e C t
      exact a B b C t
    exact Scan.next (j ▸ u) (ih e (fun _ i => a _ (List.mem_cons_of_mem _ i)))

omit [NeZero L] in
theorem Tight.zero (h : Tight b μ (fun _ => True) X) :
    Fuel b μ X (fun _ => 0) := by
  refine ⟨fun _ => le_rfl,fun A i j k D u => ?_⟩
  have v := jump_le.mpr (h _ i j k trivial _ u)
  simp [extra,Nat.sub_eq_zero_of_le v]

theorem Tight.price (h : Tight b μ (fun _ => True) X) (i : x ∈ X) :
    ticket x X + 4*rank b μ X ≤ labor b μ X + 2*X.card := by
  have t := h.zero.ticket i
  simp only [sum_const_zero,add_zero] at t
  exact_mod_cast t

end Trunk
end HH
