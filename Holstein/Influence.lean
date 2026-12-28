module

public import Holstein.Ripple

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

variable {f : V → ℝ} {b : ℝ} (h : G.Light w) (p : G.Light w')
include h p

theorem influence (s : ∀ j, 0 ≤ f j)
    (u : ∀ A C, C ∈ G.clan i A → 2 * |G.changeTerm w A C i - G.changeTerm w' A C i| ≤
      decay^C.card * ∑ j ∈ G.halo C, f j) : drift w w' i ≤ G.ripple f i := by
  have l := decay_pos
  refine drift_le fun A => ?_
  have e := log_bottom (G.bounded h i A) (G.bounded p i A)
  apply e.trans
  rw [← sub_sub_sub_cancel_right _ _ 1,G.reduce h (G.healthy h _).1,G.reduce p (G.healthy p _).1,
    ← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by norm_num : (0:ℝ)≤2)).trans ?_
  rw [mul_sum]
  exact (sum_le_sum (s:=G.clan i A) fun C z => u _ C z).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ =>
      mul_nonneg (pow_nonneg l.le _) (sum_nonneg fun _ _ => s _))

theorem uniform_change (e : 0 ≤ b)
    (r : ∀ C, |w C-w' C| ≤ dilute^C.card*b) (j : V) : drift w w' j ≤ b := by
  obtain ⟨i,_,a⟩ := exists_max_image univ (drift w w') ⟨j,mem_univ _⟩
  let f := fun j => b+drift w w' j
  have t : drift w w' i ≤ G.ripple f i := by
    refine G.influence h p (fun _ => add_nonneg e (drift_nn ..)) ?_
    intro A C g
    have l := G.extend C (G.mem_clan.mp g).1
    have q : 1 ≤ ((G.halo C).card:ℝ) := by
      exact_mod_cast (card_pos.mpr ⟨i,l⟩ : 1 ≤ (G.halo C).card)
    refine (G.term_diff h p g (r C) e).trans ?_
    simp only [f,sum_add_distrib,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left e q) le_rfl)
      (pow_nonneg decay_pos.le _)
  refine (a j (mem_univ j)).trans ?_
  have k := t.trans (G.row f (add_nonneg e (drift_nn w w' i))
    (fun n => add_le_add le_rfl (a n (mem_univ n))) _)
  linarith only [k,e]

end Net

end Gas
end HH
