module

public import Holstein.CrestRareBill
public import Holstein.CanopyUnion
public import Holstein.CanopyHalo

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Canopy

open scoped ENNReal
open Gas Rail Period
variable {V I W : Type} [DecidableEq V] [Fintype I]
    {μ : I → ℝ≥0∞} {Y Z : I → Finset V}
    {A B C D : Finset V} {r s t : ℝ}
open scoped Classical

variable {d L b : ℕ} [NeZero L] {j : d ≤ 3}
    {X Q : I → Finset (Sites d L)}

theorem rare (j : d ≤ 3) (m : Thin μ Q (10000000*Trunk.rate b))
    (e : Thin μ (fun i => Deck.edgeSet (X i)) (100000*Trunk.rate b)) :
    Crest.Rare b univ (fun i => Deck.sites j (X i) (Q i)) μ := by
  have a := Trunk.rate_min b
  have h := m.halo (grid j L) (s:=1000000*Trunk.rate b) (by linarith) (by linarith)
  have g := h.halo (grid j L) (s:=100000*Trunk.rate b) (by linarith) (by linarith)
  have w := e.union g (s:=5000*Trunk.rate b) (by linarith) (by linarith)
  intro C
  rw [neg_mul]
  exact w C

end Canopy
end HH
