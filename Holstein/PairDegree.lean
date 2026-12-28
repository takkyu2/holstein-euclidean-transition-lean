module

public import Holstein.BarePair

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Phase

open Matrix Heat Flow Word Macro Transport EndTrace Moment

variable {X : Type} [Fintype X] [DecidableEq X]

variable {i j k : Infinity X} {D : Op (Infinity X)} {K : ℕ}

def doubles (i : Infinity X) := univ.filter fun x => (i x).1 = (false,true)

theorem loses {R : ℝ} (u : dividePair X R i j ≠ 0) : (doubles i).card < (doubles j).card := by
  have a := divide_lower X R _ _ u
  obtain ⟨x,h⟩ := witness_pair u
  have b : (i x).1 = (false,false) ∧ (j x).1 = (false,true) := by
    simp only [pairFull,of_apply,unitM] at h
    split at h
    · split at h
      · assumption
      simp at h
    exact (h rfl).elim
  refine Finset.card_lt_card ⟨fun y hy => ?_,fun s => ?_⟩
  · simp only [doubles,mem_filter,mem_univ,true_and] at hy ⊢
    rcases a y with e|e
    · rwa [← e]
    exact e.2
  have t := s (show x ∈ doubles j from mem_filter.mpr ⟨mem_univ _,b.2⟩)
  simp [doubles,b.1] at t

theorem power_degree {R : ℝ} {n : ℕ} (v : fullPower (dividePair X R) n i j ≠ 0) :
    n + (doubles i).card ≤ (doubles j).card := by
  induction n generalizing j with
  | zero =>
    by_cases e : i = j
    · simp [e]
    simp [fullPower,e] at v
  | succ n ih =>
    rw [fullPower,of_apply] at v
    by_contra p
    apply v
    rw [tsum_eq_sum (s:=∅),sum_empty]
    intro k _
    by_contra z
    have := ih (left_ne_zero_of_mul z)
    have := loses (right_ne_zero_of_mul z)
    omega

theorem truncation (X : Type) [Fintype X] [DecidableEq X] (R : ℝ)
    {n : ℕ} (d : 2*Fintype.card X < n) :
    fullPower (dividePair X R) n = 0 := by
  ext i j
  by_contra w
  have t := power_degree (show fullPower (dividePair X R) n i j ≠ 0 from w)
  have e := card_le_univ (doubles j)
  rw [Fintype.card_prod,Fintype.card_bool] at e
  omega

end Phase
end HH
