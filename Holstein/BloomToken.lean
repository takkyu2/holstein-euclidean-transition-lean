module

public import Holstein.BloomSeed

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

theorem Seed.sum (A : Finset V) : ∑ Q ∈ A.powerset, G.voucher p w A Q = partition w A := by
  apply G.blend_sum h.get h.pay h.toLight
  intro C g v
  rw [credit,debit,G.comb_one g v,G.comb_one g v]
  ring

theorem Seed.positive (A : Finset V) : 0 < partition (G.debit p) A :=
  (G.healthy h.pay A).1

theorem Seed.nonneg (A Q : Finset V) : 0 ≤ G.voucher p w A Q := by
  refine mul_nonneg (prod_nonneg fun C t => ?_) (h.positive _).le
  exact (h.fee (G.piece.mp t).2.1 (G.piece.mp t).2.2.1).1

theorem Seed.penalty (A C : Finset V) :
    partition (G.debit p) (A \ G.halo C) ≤ 2^(7*C.card) * partition (G.debit p) A := by
  apply (div_le_iff₀ (h.positive _)).mp
  have y : A \ (A \ G.halo C) ⊆ G.halo C := by
    intro j t
    obtain ⟨k,f⟩ := mem_sdiff.mp t
    exact not_not.mp fun e => f (mem_sdiff.mpr ⟨k,e⟩)
  exact (cut_down A _ sdiff_subset (fun D _ => G.healthy h.pay D)).trans
    (pow_le_pow_right₀ (by norm_num) ((card_le_card y).trans (G.halo_size _)))

end Gas.Net
end HH
