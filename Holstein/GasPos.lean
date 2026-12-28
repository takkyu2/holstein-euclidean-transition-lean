module

public import Holstein.CostRatio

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

theorem strain {k : ℕ} (e : 1 ≤ k) :
    8*(dilute^k*2^(7*k)) ≤ decay^k := by
  have h := dilute_pos
  rw [pow_mul,← mul_pow]
  refine (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (show 1 ≤ (8:ℝ) by norm_num) (show k ≠ 0 by omega)) (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num [dilute,decay]) _

theorem ratio_bound (h : G.Light w) (p : ∀ C ⊆ A.erase i, Certified w C) :
    |ratio w i A - 1| ≤ 1/2 := by
  have b := (p _ Subset.rfl).1
  have l := decay_pos
  have n := dilute_pos
  rw [G.reduce h b]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (le_trans (G.mass_limit i) (by norm_num))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun C => C ⊆ A) (G.family i))
    (fun C _ _ => by positivity))
  refine sum_le_sum fun C v => ?_
  have g := G.partial_subset v
  have t := (p _ g).1
  have k : 1 ≤ C.card := card_pos.mpr ⟨_,(G.mem_clan.mp v).1⟩
  have d := (cut_down _ _ g p).trans (pow_le_pow_right₀ (show 1 ≤ (2:ℝ) by norm_num)
    ((card_le_card (G.diff_subset C A i)).trans (G.halo_size _)))
  rw [abs_mul,abs_of_pos (div_pos t b)]
  refine (mul_le_mul (h.small C) d (div_pos t b).le (by positivity)).trans ?_
  refine le_trans ?_ (le_mul_of_one_le_left (pow_nonneg l.le C.card) (by exact_mod_cast k))
  linarith only [strain k,show (0:ℝ) ≤ dilute^C.card*2^(7*C.card) by positivity]

theorem healthy (h : G.Light w) (A : Finset V) : Certified w A := by
  induction num : A.card using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    have p (i : V) (u : i ∈ A) :
        (∀ C ⊆ A.erase i, Certified w C) := by
      intro C g
      exact ih _ (by rw [← num]; exact lt_of_le_of_lt (card_le_card g) (card_erase_lt_of_mem u)) _ rfl
    have a : 0 < partition w A := by
      rcases A.eq_empty_or_nonempty with rfl|⟨i,u⟩
      · simp [partition,h.vac]
      have r := (abs_le.mp (G.ratio_bound h (p i u))).1
      have b := (p i u _ Subset.rfl).1
      have t : 0 < partition w A / partition w (A.erase i) := by
        change 0 < ratio w i A
        linarith only [r]
      exact (div_pos_iff_of_pos_right b).mp t
    refine ⟨a,fun i => ?_⟩
    by_cases u : i ∈ A
    · exact G.ratio_bound h (p i u)
    · simp [ratio,erase_eq_of_notMem u,div_self a.ne']

end Net

end Gas
end HH
