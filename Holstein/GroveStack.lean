module

public import Holstein.GroveSeparation

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Grove

open scoped ENNReal
open Period Z8 Wave Glow Globe
variable {d L r R N : ℕ} {x y z : Sites d L} {i j : Fin d}
    {A B C D : Finset (Roads d L)} {S T : Finset (Finset (Roads d L))}
    {U V : Glow.Field d L → ℝ} {F G H : Glow.Field d L}
    {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}
    {l o : List (Sites d L)} {k m δ s t : ℝ}
variable [NeZero L] {M M' : Finset (Sites d L)}
variable {u v w : ℝ} {C₀ : Finset (Roads d L)}
variable {a c : Token d L} {p q : List (Token d L)} {O : Glow.Field d L → ℝ≥0∞}

structure Stack (M : Finset (Sites d L)) (p : List (Token d L))
    (S : Finset (Finset (Roads d L))) (B : Finset (Roads d L))
    (u k : ℝ) (n : ℕ) (P U : Glow.Field d L → ℝ) : Prop where
  law : Law S (regions M p) B (u+unit n) (unit n) k (loss k n) (slack n) P U
  safe : Safe S (cores M p)
  fresh : Fresh B n p

theorem Stack.advance (p₀ : Stack M p S B u k N P U) (h : 1024 ≤ k)
    (a : ∀ c ∈ p, N+1 ≤ c.n) : Stack M p S ∅ u k (N+1) P U := by
  refine ⟨?_,p₀.safe,fun c g => ⟨a c g,fun _ => disjoint_empty_left _⟩⟩
  rw [loss_next]
  refine p₀.law.finish ?_ (unit_pos _).le (slack_pos _).le ?_
  · rw [unit_next,add_assoc]
  rw [← loss_next]
  exact loss_ok h _

theorem Stack.advance_to (p₀ : Stack M p S B u k N P U) (h : 1024 ≤ k)
    (e : N ≤ R) (a : ∀ c ∈ p, R ≤ c.n) :
    ∃ B, Stack M p S B u k R P U := by
  induction R,e using Nat.le_induction with
  | base => exact ⟨B,p₀⟩
  | succ r _ ih =>
    obtain ⟨A,t⟩ := ih (fun c g => le_trans (Nat.le_succ _) (a c g))
    exact ⟨_,t.advance h a⟩

theorem Stack.align (p₀ : Stack M (a::p) S B u k N P U) (h : 1024 ≤ k)
    (q : Plan k M (a::p)) : ∃ B, Stack M (a::p) S B u k a.n P U := by
  apply p₀.advance_to h (p₀.fresh a List.mem_cons_self).1
  intro c g
  rcases List.mem_cons.mp g with rfl|v
  · exact le_rfl
  exact ((List.pairwise_cons.mp q.order).1 _ v).1

end Grove
end HH
