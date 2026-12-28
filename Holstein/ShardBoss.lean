module

public import Holstein.BoardSize

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

variable {V : Type} [DecidableEq V] (G : Net V) (R : Finset V)


def boss (v : V) : V :=
  if h : v ∈ G.halo R then (G.halo_mem.mp h).choose else v

theorem nearby (v : V) : v ∈ G.stars (boss G R v) := by
  rw [boss]
  split
  · next h => exact (G.halo_mem.mp h).choose_spec.2
  exact G.center _

theorem assign (p : Fold.Spaced G R) {v i : V} (t : i ∈ R) (a : v ∈ G.stars i) :
    boss G R v = i := by
  have h := G.halo_mem.mpr ⟨i,t,a⟩
  rw [boss,dite_eq_left h]
  obtain ⟨u,w⟩ := (G.halo_mem.mp h).choose_spec
  by_contra d
  exact disjoint_left.mp (p _ u _ t d) w a

theorem same_boss (p : Fold.Spaced G R) {i j : V} (a : j ∈ G.stars i)
    (t : i ∈ R ∨ j ∈ R) : boss G R i = boss G R j := by
  rcases t with q|q
  · rw [assign G R p q (G.center _),assign G R p q a]
  rw [assign G R p q (G.sym a),assign G R p q (G.center _)]

end Shard
end HH
