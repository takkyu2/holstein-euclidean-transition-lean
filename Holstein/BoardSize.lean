module

public import Holstein.BoardNorm

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard.Board

open Word Matrix Phase Port Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (M : Board V E)
    (b : Bool) (I A : Finset V)


structure Good (R : Finset V) : Prop where
  center : ∀ s ∈ R, M.side s = false ∧ M.boss s = s
  ports : ∀ i ∈ M.rim, M.port false i ∉ R
  seen : R ⊆ M.centers
  small : ∀ b i, M.Small b {i}

variable [Fintype E]

theorem sizes (a : ∀ i, ∃ H : Finset V, H.card ≤ 8 ∧ ∀ v, M.boss v = i → v ∈ H)
    (d : ∀ D, (touch M.g D).card ≤ 6*D.card) (i : V) :
    M.Small b {i} := by
  obtain ⟨H,j,r⟩ := a i
  let F := touch M.g H
  have y : F.card ≤ 48 := (d _).trans (Nat.mul_le_mul_left 6 j)
  have h (v) (l : M.holds b {i} v) : v ∈ H := r v (mem_singleton.mp l.2)
  constructor
  · intro A
    have r : M.pool b {i} A ⊆ keys M.g A F := by
      intro k t
      obtain ⟨e,_,z,w⟩ := (mem_keys ..).mp (mem_filter.mp t).1
      have l : M.holds b {i} (owner M.g k) := (mem_filter.mp t).2
      rw [← w,root] at l
      rw [← w]
      exact key_mem _ _ _ (touch_end _ _ (h _ l))
    exact (card_le_card r).trans ((keys_card ..).trans (by omega))
  · have r : M.inner b {i} ⊆ F :=
      fun _ t => (mem_touch ..).mpr (Or.inl (h _ (M.link b _ t).2.1))
    exact (card_le_card r).trans (by omega)
  have r : M.wires b {i} ⊆ F := fun _ t => touch_end _ _ (i:=(_,M.dir b _))
    (h _ (M.place b _ t).2)
  exact (card_le_card r).trans (by omega)

end Shard.Board
end HH
