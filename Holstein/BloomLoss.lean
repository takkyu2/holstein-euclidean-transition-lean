module

public import Holstein.BloomToken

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

theorem Seed.loss (A : Finset V) (n : C.Nonempty) (l : G.linked C) (e : G.apart C D) :
    G.voucher p w A (C ∪ D) ≤ (256*p)^C.card * G.voucher p w A D := by
  have s := h.penalty (A \ G.halo D) C
  have t := h.pos
  have u : 0 ≤ G.credit p w D :=
    prod_nonneg fun _ g => (h.fee (G.piece.mp g).2.1 (G.piece.mp g).2.2.1).1
  have j := mul_le_mul (mul_le_mul_of_nonneg_right (h.fee n l).2 u)
    s (h.positive _).le (by positivity)
  have y : G.credit p w (C ∪ D) = (p^C.card+w C)*G.credit p w D := by
    rw [credit,G.comb_mul e,G.comb_one n l]
  rw [voucher,voucher,y,union_comm,G.remove_union]
  refine j.trans_eq ?_
  rw [pow_mul,show (256:ℝ)*p = 2*p*2^7 by ring,mul_pow (2*p)]
  ring

omit [Fintype V] in
theorem Seed.cap (g : 0 < r) (v : r ≤ 1) (d : 256*p ≤ decay*r)
    (B C : Finset V) :
    (256*p)^C.card * r^(B \ C).card ≤ decay^C.card * r^B.card := by
  have t := h.pos
  have y : B.card ≤ C.card + (B \ C).card :=
    (card_le_card (show B ⊆ C ∪ (B \ C) by
      intro x b;by_cases a : x ∈ C
      · exact mem_union_left _ a
      exact mem_union_right _ (mem_sdiff.mpr ⟨b,a⟩))).trans (card_union_le ..)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) d _) (by positivity)).trans ?_
  rw [mul_pow,mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one g.le v y) (pow_nonneg decay_pos.le _)

end Gas.Net
end HH
