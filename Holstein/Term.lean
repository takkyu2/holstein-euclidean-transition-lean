module

public import Holstein.Drift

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

variable {b : ℝ} {w w' : Finset V → ℝ} (h : G.Light w) (p : G.Light w')
include h p

def changeTerm (w : Finset V → ℝ) (A C : Finset V) (i : V) :=
  w C * (partition w (A \ G.halo C) / partition w (A.erase i))


omit p in
theorem partial_bound (a : C ∈ G.clan i A) :
    partition w (A \ G.halo C) / partition w (A.erase i) ≤ 2^(7*C.card) :=
  (cut_down _ _ (G.partial_subset a) (fun _ _ => G.healthy h _)).trans
    (pow_le_pow_right₀ (by norm_num) ((card_le_card (G.diff_subset C A i)).trans (G.halo_size _)))

omit p in
theorem term_small (a : C ∈ G.clan i A) :
    |G.changeTerm w A C i| ≤ dilute^C.card * 2^(7*C.card) := by
  have v := dilute_pos
  rw [changeTerm,abs_mul,abs_of_pos (div_pos (G.healthy h _).1 (G.healthy h _).1)]
  exact mul_le_mul (h.small C) (G.partial_bound h a)
    (div_pos (G.healthy h _).1 (G.healthy h _).1).le (by positivity)

theorem term_cut (a : C ∈ G.clan i A) :
    2 * |G.changeTerm w A C i - G.changeTerm w' A C i| ≤ decay^C.card := by
  have v := dilute_pos
  have z := abs_sub (G.changeTerm w A C i) (G.changeTerm w' A C i)
  have k : 1 ≤ C.card := card_pos.mpr ⟨_,(G.mem_clan.mp a).1⟩
  linarith only [z,G.term_small h a,G.term_small p a,strain k,
    show 0 ≤ dilute^C.card * 2^(7*C.card) by positivity]

theorem term_diff (a : C ∈ G.clan i A) (t : |w C - w' C| ≤ dilute^C.card*b) (m : 0 ≤ b) :
    2 * |G.changeTerm w A C i - G.changeTerm w' A C i| ≤
      decay^C.card * (b + ∑ j ∈ G.halo C, drift w w' j) := by
  let X := A \ G.halo C
  let Y := A.erase i
  let r := fun v => partition v X / partition v Y
  have v : 0 < r w := div_pos (G.healthy h _).1 (G.healthy h _).1
  have u : 0 < r w' := div_pos (G.healthy p _).1 (G.healthy p _).1
  let k : ℝ := 2^(7*C.card)
  have r₁ : r w ≤ k := G.partial_bound h a
  have r₂ : r w' ≤ k := G.partial_bound p a
  have j : |r w-r w'| ≤ k * ∑ j ∈ G.halo C, drift w w' j :=
    (log_top v u r₁ r₂).trans (mul_le_mul_of_nonneg_left
      ((G.telescope h p _ _ (G.partial_subset a)).trans (sum_le_sum_of_subset_of_nonneg
        (G.diff_subset C A i) (fun i _ _ => drift_nn ..))) (v.le.trans r₁))
  have l : 0 ≤ (∑ j ∈ G.halo C, drift w w' j) := sum_nonneg fun _ _ => drift_nn ..
  have d : 1 ≤ C.card := card_pos.mpr ⟨_,(G.mem_clan.mp a).1⟩
  have f := dilute_pos
  change 2*|w C * r w - w' C * r w'| ≤ _
  rw [show w C * r w - w' C * r w' = (w C-w' C)*r w + w' C*(r w-r w') by ring]
  have e := abs_add_le ((w C-w' C)*r w) (w' C*(r w-r w'))
  rw [abs_mul,abs_mul,abs_of_pos v] at e
  have o := (strain d)
  change 8*(dilute^C.card*k) ≤ _ at o
  have y := decay_pos
  linarith only [e,mul_le_mul t r₁ v.le (by positivity),
    mul_le_mul (p.small C) j (abs_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_right o (add_nonneg m l),mul_nonneg (pow_nonneg y.le C.card)
      (add_nonneg m l)]

end Net

end Gas
end HH
