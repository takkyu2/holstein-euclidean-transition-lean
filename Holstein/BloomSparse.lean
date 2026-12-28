module

public import Holstein.BloomHitLoss

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Gas.Net

open Wall
variable {V : Type} [DecidableEq V] (G : Net V)
    {A B C D : Finset V} {i j : V} {w u t : Finset V → ℝ} {p r : ℝ}
open scoped Classical
variable [Fintype V]
variable {G} (h : G.Seed p w)
include h

theorem Seed.sparse (g : 0 < r) (v : r ≤ 1) (d : 256*p ≤ decay*r)
    (A B : Finset V) : G.tail p w A B ≤ r^B.card * partition w A := by
  have t := h.pos
  have a := (G.healthy h.toLight A).1
  induction num : B.card using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    rcases B.eq_empty_or_nonempty with rfl|⟨i,k⟩
    · rw [h.empty,← num,card_empty,pow_zero,one_mul]
    rw [G.tail_step k]
    have y := mul_le_mul_of_nonneg_right (G.clan_mass i A)
      (show 0 ≤ r^B.card * partition w A by positivity)
    rw [one_mul,sum_mul,num] at y
    refine le_trans ?_ y
    refine sum_le_sum fun C z => (h.tail_cost z B).trans ?_
    have f : (B \ C).card < n := by
      rw [← num]
      exact card_lt_card ⟨sdiff_subset,fun e => (mem_sdiff.mp (e k)).2 (G.mem_clan.mp z).1⟩
    refine (mul_le_mul_of_nonneg_left (ih _ f _ rfl) (by positivity : 0 ≤ (256*p)^C.card)).trans ?_
    rw [← mul_assoc,← mul_assoc,← num]
    exact mul_le_mul_of_nonneg_right (h.cap g v d B C) a.le

theorem Seed.marked (g : 0 < r) (v : r ≤ 1) (d : 256*p ≤ decay*r)
    (A B : Finset V) :
    (∑ Q ∈ A.powerset with B ⊆ Q, G.voucher p w A Q) ≤ r^B.card * partition w A := by
  rw [sum_filter];exact h.sparse g v d A B

end Gas.Net
end HH
