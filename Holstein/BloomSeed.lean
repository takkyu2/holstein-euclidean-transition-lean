module

public import Holstein.BloomRecur

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Gas.Net

open Wall
variable {V : Type} [DecidableEq V] (G : Net V)
    {A B C D : Finset V} {i j : V} {w u t : Finset V → ℝ} {p r : ℝ}
open scoped Classical

structure Seed (p : ℝ) (w : Finset V → ℝ) : Prop extends G.Light w where
  pos : 0 < p
  tiny : 2*p ≤ dilute
  cost : ∀ C, C.Nonempty → G.linked C → |w C| ≤ p^C.card

def debit (p : ℝ) := G.combine (fun C => -(p^C.card))

def credit (p : ℝ) (w : Finset V → ℝ) := G.combine (fun C => p^C.card + w C)

def voucher (p : ℝ) (w : Finset V → ℝ) (A Q : Finset V) :=
  G.credit p w Q * partition (G.debit p) (A \ G.halo Q)

variable {G} (h : G.Seed p w)

include h

theorem Seed.fee (n : C.Nonempty) (l : G.linked C) :
    0 ≤ p^C.card + w C ∧ p^C.card + w C ≤ (2*p)^C.card := by
  obtain ⟨a,b⟩ := abs_le.mp (h.cost C n l)
  have t := h.pos
  constructor
  · linarith only [a]
  rw [mul_pow]
  have g := le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (card_pos.mpr n).ne'
  exact (show p^C.card + w C ≤ 2*p^C.card by linarith only [b]).trans
    (mul_le_mul_of_nonneg_right g (by positivity))

variable [Fintype V]

theorem Seed.pay : G.Light (G.debit p) := by
  apply G.comb_light
  intro C _ _
  have t := h.pos
  rw [abs_neg,abs_of_pos (by positivity)]
  exact pow_le_pow_left₀ t.le (by linarith only [h.tiny,t]) _

theorem Seed.get : G.Light (G.credit p w) := by
  apply G.comb_light
  intro C a b
  obtain ⟨i,j⟩ := h.fee a b
  rw [abs_of_nonneg i]
  have t := h.pos
  exact j.trans (pow_le_pow_left₀ (by positivity) h.tiny _)

end Gas.Net
end HH
