module

public import Holstein.GroveChoose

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

def tax (u : ℝ) (a : Token d L) (F : Glow.Field d L) :=
  8*(cost d u a.n)^2*‖limitTo a.zone F‖^2

theorem charge_le (u : ℝ) (h : A ⊆ a.zone) (F : Glow.Field d L) :
    Globe.charge A (cost d u a.n) F ≤ tax u a F := by
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (confined A F) 2).trans ?_)
    (by positivity)
  rw [part_sq,part_sq]
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

theorem Stack.pop (r : Stack M (a::p) S B u k a.n P U)
    (q : Plan k M (a::p)) (d₀ : 1 ≤ d) (d₁ : d ≤ 3) (h : 1024 ≤ k) (u₀ : 0 ≤ u)
    (c : Chosen S a k U A l) (w : foot a.core ⊆ A) :
    Stack M p (insert A S) (B ∪ A) u k a.n
      (fun x => P x + Globe.charge A (cost d u a.n) x) (settle l k a.move a.wet U) := by
  obtain ⟨g,t⟩ := q.head
  have y := ((r.fresh a List.mem_cons_self).2 rfl).mono_right c.inside
  have b : Safe S (cores M p) := r.safe.sub subset_union_right
  have f := (r.safe.sub (M':=a.core) subset_union_left).accept g.spins
  refine ⟨?_,b.insert c.inside g.small t,q.fresh r.fresh c.inside⟩
  have e := r.law
  rw [regions] at e
  exact e.update d₀ d₁ c y w ((foot_nonempty d₀ g).mono w) (t.clean c.inside)
    (add_pos (loss_pos h _) (slack_pos _)) (loss_small h _) f g.norm
    (cost_ok u₀ c.inside) (g.contract h)

end Grove
end HH
