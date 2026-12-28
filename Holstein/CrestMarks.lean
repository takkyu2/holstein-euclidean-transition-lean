module

public import Holstein.MeltFlaw

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Crest

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea Melt
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}
variable {i j : Roads d L} {r : List (Roads d L)}
    {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {r₀ : Roads d L → Mode} {R : Glow.Field d L → ℝ}
variable {Y Z : Finset (Sites d L)} {p : Roads d L → Mode}

section
omit [NeZero L]

theorem marks_eq (v : T ⊆ Iᶜ) (τ : ℝ) (C : Finset (Sites d L)) (G : Glow.Field d L) :
    marks τ (optionAt I T C) G = ∏ i ∈ T, Melt.mark τ Mode.wet (G i) := by
  rw [marks,← prod_subset (subset_univ T) (f:=fun i => Melt.mark τ (optionAt I T C i) (G i))
    (fun i _ w => by by_cases a : i.1 ∈ C <;> by_cases t : i ∈ I <;>
      simp [Melt.mark,optionAt,a,w,t])]
  exact prod_congr rfl fun i t => by simp [optionAt,mem_compl.mp (v t),t]

theorem cost_marks (h : Rule b τ) (v : T ⊆ Iᶜ) (a : bounded G) (C : Finset (Sites d L)) :
    marks τ (optionAt I T ∅) G ≤
      Rail.pos (-5000*Trunk.rate b*(T ∩ foot C).card) * marks τ (release I T C) G := by
  rw [marks_eq v,release,marks_eq (sdiff_subset.trans v),
    ← prod_sdiff (s₁:=T ∩ foot C) inter_subset_left,show T \ (T ∩ foot C) = T \ foot C by ext i;simp,mul_comm]
  apply mul_le_mul_of_nonneg_right _ bot_le
  refine (prod_le_prod (s:=T ∩ foot C) fun i _ => h.tail _ (a i)).trans_eq ?_
  rw [← pos_sum,sum_const,nsmul_eq_mul,mul_comm]

end

end Crest
end HH
