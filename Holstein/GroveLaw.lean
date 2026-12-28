module

public import Holstein.GroveRate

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

structure Law (S T : Finset (Finset (Roads d L))) (B : Finset (Roads d L))
    (u v k m δ : ℝ) (P U : Glow.Field d L → ℝ) : Prop where
  tree : Nested S
  pos : 0 ≤ u
  budget : 0 ≤ v
  stable : Reserve (joint S) k m P B δ U
  even : Twin U U
  sep : ∀ A, Clean S A → Clean T A → Separates A U
  lip : ∀ A, Clean S A → Clean T A →
    Lip (spanOn A) (Wave.base k) U (rate u v B A)

variable (p : Law S T B u v k m δ P U)
include p

theorem Law.elastic : Elastic U k (rate u v B univ) := by
  have g := p.lip _ (clean_univ _) (clean_univ _)
  intro x y _
  exact g x y (fun e h => (h (mem_univ _)).elim)

theorem Law.nn : 0 ≤ rate u v B univ := rate_nn p.pos p.budget _ _

theorem Law.finish (a : u+v ≤ w) (b : 0 ≤ t) {δ' : ℝ} (y : 0 ≤ δ') (j : m+δ+δ'<k) :
    Law S T ∅ w t k (m+δ) δ' P U := by
  exact ⟨p.tree,by linarith only [p.pos,p.budget,a],b,Reserve.start p.stable.profile y j,
    p.even,p.sep,fun A f g => (p.lip A f g).grow (rate_finish p.budget a _ _)⟩

end Grove
end HH
