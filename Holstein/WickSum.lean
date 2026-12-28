module

public import Holstein.WickLocalTerm

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wick

open Period Gas Shard Glow
variable {d L n : ℕ} [NeZero L] {v : d ≤ 3}
    {C A B Q M : Finset (Sites d L)} {x y z : Sites d L}
    {F D U V : Glow.Field d L} {e : Roads d L} {s h : ℝ}
    {P : Glow.Field d L →+ ℝ}
variable {p : ℝ} {w : (Roads d L → ℝ) → Finset (Sites d L) → ℝ}
    {k : ℝ} {Y : Finset (Sites d L)} {l : List (Grove.Token d L)}
    {I T : Finset (Roads d L)}

def energy (v : d ≤ 3) (p : ℝ) (w : (Roads d L → ℝ) → Finset (Sites d L) → ℝ)
    (Q : Finset (Sites d L)) (F : Glow.Field d L) :=
  ∑ C ∈ (grid v L).pieces Q, term p w C F

theorem member (u : C ∈ (grid v L).pieces Q) : Good v C :=
  ⟨((grid v L).piece.mp u).2.1,((grid v L).piece.mp u).2.2.1⟩

theorem sum_touch (v : d ≤ 3) (Q : Finset (Sites d L)) (g : Roads d L → ℝ)
    (t : ∀ i, 0 ≤ g i) :
    (∑ C ∈ (grid v L).pieces Q, ∑ e ∈ incident C, g e) ≤ ∑ e, g e := by
  have a : Set.PairwiseDisjoint (↑((grid v L).pieces Q)) incident :=
    fun _ h _ j e => isolated v ((grid v L).exclude h j e)
  rw [← sum_biUnion a]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => t _

variable (f : Faithful v p w)
include f

theorem Faithful.sum_lip (Q : Finset (Sites d L)) (F D : Glow.Field d L) :
    |energy v p w Q (F+D) - energy v p w Q F| ≤ ∑ e, |D e| := by
  rw [energy,energy,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun _ g => f.lip (member g) F D).trans
    (sum_touch v Q _ fun _ => abs_nonneg _))

theorem Faithful.sum_chord (Q : Finset (Sites d L)) (F D : Glow.Field d L) :
    |Wave.chord (energy v p w Q) F D| ≤ ‖D‖^2 := by
  simp only [Wave.chord,energy,mul_sum,← sum_add_distrib,← sum_sub_distrib,
    EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun _ g => f.chord (member g) F D).trans
    (sum_touch v Q _ fun _ => sq_nonneg _))

end Wick
end HH
