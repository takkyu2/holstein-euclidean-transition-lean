module

public import Holstein.Influence

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas

open Wall

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : Net V) {A B C D : Finset V} {i j : V}
open scoped Classical

namespace Net

variable {w w' : Finset V → ℝ}

theorem seal_bound (h : G.Light w) (p : G.Light w')
    (v : ∀ C, G.halo C ⊆ D → w C = w' C) :
    ∑ i ∈ D, drift w w' i ≤ (G.border D).card := by
  let f := fun j => (if j ∈ D then drift w w' j else 0) +
    (if j ∈ G.border D then 1 else 0)
  have s (j) : 0 ≤ f j := by
    simp only [f];split_ifs <;> linarith only [drift_nn w w' j]
  have l (i) (g : i ∈ D) : drift w w' i ≤ G.ripple f i := by
    refine G.influence h p s ?_
    intro A C t
    have b := decay_pos
    by_cases e : G.halo C ⊆ D
    · have r : |w C - w' C| ≤ dilute^C.card*0 := by simp [v C e]
      refine (G.term_diff h p t r le_rfl).trans ?_
      rw [zero_add]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg b.le _)
      refine sum_le_sum fun j q => ?_
      simp only [f,ite_eq_left (e q)]
      split <;> linarith
    obtain ⟨j,m,y⟩ := G.crossing (G.mem_clan.mp t).2.1 (G.mem_clan.mp t).1 g e
    have k : 1 ≤ f j := by
      simp only [f,ite_eq_left y]
      split <;> linarith only [drift_nn w w' j]
    exact (G.term_cut h p t).trans (le_mul_of_one_le_right (pow_nonneg b.le _)
      (k.trans (single_le_sum (fun j _ => s j) m)))
  have z : ∑ i, f i = (∑ i ∈ D, drift w w' i) + (G.border D).card := by
    simp only [f,sum_add_distrib,← sum_filter]
    simp
  have e := (sum_le_sum l).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (pow_nonneg decay_pos.le _)
      (sum_nonneg fun _ _ => s _))).trans (G.columns f s))
  rw [z] at e
  linarith only [e,Nat.cast_nonneg (α:=ℝ) (G.border D).card]

end Net

end Gas
end HH
