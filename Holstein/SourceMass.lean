module

public import Holstein.SourceDeletion

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas.Net

open Wall

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : Net V) {A B C D : Finset V} {i j : V}
open scoped Classical
variable {w : Finset V → ℝ} {z : Finset V → ℂ} {K : ℝ}


theorem mass_drop (h : G.Light w) (A : Finset V) (i : V) :
    (∑ C ∈ G.clan i A, dilute^C.card * partition w (A \ G.halo C)) ≤
      partition w (A.erase i) := by
  have b := (G.healthy h (A.erase i)).1
  have l := decay_pos
  have n := dilute_pos
  rw [← div_le_one b,sum_div]
  refine le_trans ?_ (le_trans (G.mass_limit i) (by norm_num))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun C => C ⊆ A) (G.family i))
    (fun C _ _ => by positivity))
  refine sum_le_sum fun C v => ?_
  have k : 1 ≤ C.card := card_pos.mpr ⟨_,(G.mem_clan.mp v).1⟩
  have d := (cut_down _ _ (G.partial_subset v) (fun _ _ => G.healthy h _)).trans
    (pow_le_pow_right₀ (show 1 ≤ (2:ℝ) by norm_num)
      ((card_le_card (G.diff_subset C A i)).trans (G.halo_size _)))
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left d (by positivity)).trans ?_
  refine le_trans ?_ (le_mul_of_one_le_left (pow_nonneg l.le C.card) (by exact_mod_cast k))
  linarith only [strain k,show (0:ℝ) ≤ dilute^C.card*2^(7*C.card) by positivity]

end Gas.Net
end HH
