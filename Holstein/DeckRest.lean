module

public import Holstein.DeckHall

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Deck

open scoped ENNReal
open Period Wave Glow Globe Grove Trunk Rail Flip Sea Cove Gas Wick
variable {d L b n m N : ℕ} [NeZero L] {x y z : Sites d L}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ p t : ℝ} {u v : Loop.Chain d L ℤ}
    {i j : Roads d L} {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {R : Glow.Field d L → ℝ} {r w : Sites d L → ℝ≥0∞} {c t₀ j₀ : ℝ≥0∞}
variable {j₃ : d ≤ 3} {X Q Y : Finset (Sites d L)}
    {w₀ : (Roads d L → ℝ) → Finset (Sites d L) → ℝ}

theorem pole_off (g : x ∉ X) (a : i ∈ inside X) (s : ℝ) : (s • pole x) i = 0 := by
  have j := interior.mp a
  simp only [PiLp.smul_apply,pole,grad_eval,ite_eq_right (show i.1 ≠ x from ne_of_mem_of_not_mem j.1 g),
    ite_eq_right (show i.1 + Period.shift i.2 ≠ x from ne_of_mem_of_not_mem j.2 g),sub_self,smul_zero]

theorem bond_off (g : x ∉ X) (τ : ℝ) : idle (bond τ (inside X)) (pole x) := by
  intro F s
  unfold bond score
  refine congrArg Rail.pos (sum_congr rfl fun i h => ?_)
  rw [PiLp.add_apply,pole_off g h,add_zero]

theorem correction_off (f : Faithful j₃ p w₀) (g : x ∉ (grid j₃ L).halo Q)
    (F : Glow.Field d L) (s : ℝ) :
    Wick.energy j₃ p w₀ Q (F+s • pole x) = Wick.energy j₃ p w₀ Q F := by
  refine sum_congr rfl fun C t => sub_eq_zero.mp (abs_nonpos_iff.mp
    (f.first (Wick.member t) F le_rfl ?_))
  intro i b
  have v : x ∉ (grid j₃ L).halo C := fun u => g ((grid j₃ L).near_subset
    ((grid j₃ L).piece.mp t).1 u)
  rw [pole_off v (interior.mpr (Shard.both_near j₃ b)),abs_zero]

theorem inactive (f : Faithful j₃ p w₀) (g : x ∈ free j₃ X Q) (τ : ℝ) :
    idle (integrand τ (Wick.energy j₃ p w₀ Q) (inside Xᶜ) 1) (pole x) := by
  intro F s
  obtain ⟨u,b⟩ := mem_sdiff.mp g
  simp only [integrand,Melt.readings,correction_off f b,bond_off (notMem_compl.mpr u) τ F s,
    Pi.one_apply]

end Deck
end HH
