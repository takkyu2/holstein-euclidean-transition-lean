module

public import Holstein.BoardAdjust
public import Holstein.BoardSize

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard.Board

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (M : Board V E)
    (A : Finset V) {R T U : Finset V} (S : Trial ρ₀) (z : V → Sew.Tag)


def pick (i : V) (b : Bool) := if b then insert i A else A

variable (u : M.Good R)

include u in
theorem left (t : T ⊆ R) : M.Agree true M.centers A (A ∪ T) := by
  intro v h
  have d : v ∉ T := fun f => Bool.false_ne_true ((u.center _ (t f)).1.symm.trans h.1)
  simp [d]

include u in
theorem same (t : T ⊆ R) : M.Stable false (A ∪ T) A := by
  intro i d
  simp [show M.port false i ∉ T from fun h => u.ports i d (t h)]

include u in
theorem away (t : T ⊆ R) {i : V} (h : i ∉ R) : M.Agree false {i} (A ∪ T) A := by
  intro v p
  have r : v ∉ T := by
    intro w
    have b := mem_singleton.mp p.2
    have f := (u.center _ (t w)).2
    exact h ((f.symm.trans b) ▸ t w)
  simp [r]

include u in
theorem picked (t : T ⊆ R) (i : V) :
    M.Agree false {i} (A ∪ T) (pick A i (Fold.bit T i)) := by
  intro v p
  have m : v ∈ T → v = i := fun f => (u.center _ (t f)).2.symm.trans (mem_singleton.mp p.2)
  by_cases d : v = i
  · subst v
    by_cases w : i ∈ T <;> simp [pick,Fold.bit,w]
  have e := mt m d
  by_cases w : i ∈ T <;> simp [pick,Fold.bit,w,e,d]

include u in
theorem stable_pick {i : V} (h : i ∈ R) (b : Bool) : M.Stable false (pick A i b) A := by
  cases b
  · exact fun _ _ => Iff.rfl
  change M.Stable false (insert i A) A
  rw [← union_singleton]
  exact M.same A u (singleton_subset_iff.mpr h)

end Shard.Board
end HH
