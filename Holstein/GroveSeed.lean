module

public import Holstein.GroveExecute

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

structure Seed (T : Finset (Finset (Roads d L))) (u k : ℝ)
    (U : Glow.Field d L → ℝ) : Prop where
  pos : 0 ≤ u
  lo : ∀ v, Wave.lower U v ((k-k/32)*‖v‖^2)
  hi : ∀ v, upper U v ((k+k/32)*‖v‖^2)
  even : Twin U U
  sep : ∀ A, Clean T A → Separates A U
  lip : ∀ A, Clean T A → Lip (spanOn A) (Wave.base k) U (u*A.card)

omit [NeZero L] in
theorem Seed.elastic (s : Seed T u k U) :
    Elastic U k (u*(univ : Finset (Roads d L)).card) :=
  fun x v _ => s.lip _ (clean_univ _) x v (fun _e h => (h (mem_univ _)).elim)

theorem Seed.start (s : Seed (regions M p) u k U) (q : Plan k M p) (h : 1024 ≤ k) :
    Stack M p ∅ ∅ u k 1 0 U := by
  have a : Profile (joint ∅) k (loss k 1) 0 U := by
    rw [show loss k 1 = k/32 by norm_num [loss,slack,unit]]
    refine ⟨⟨by simp,by simp,by simp⟩,by linarith,by linarith,?_,?_,s.hi⟩
    · intro x v;unfold line;exact s.elastic.cont.comp (by fun_prop)
    simpa using s.lo
  refine ⟨⟨by simp [Nested],add_nonneg s.pos (unit_pos 1).le,(unit_pos 1).le,
    Reserve.start a (slack_pos _).le (loss_ok h _),s.even,fun _ _ t => s.sep _ t,?_⟩,
    by simp [Safe],fun a t => ⟨(q.member a t).1.positive,fun _ => disjoint_empty_left _⟩⟩
  intro A _ e
  apply (s.lip A e).grow
  simp only [rate,empty_inter,card_empty,Nat.cast_zero,mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (unit_pos _).le) (by positivity)

theorem Plan.evaluate (q : Plan k M p) (s : Seed (regions M p) u k U)
    (d₀ : 1 ≤ d) (d₁ : d ≤ 3) (h : 1024 ≤ k) :
    ∃ T Q V, Result M p u k 0 U T Q V :=
  (s.start q h).execute q d₀ d₁ h s.pos

end Grove
end HH
