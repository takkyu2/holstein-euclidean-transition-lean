module

public import Holstein.ShardUnion

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)
variable (S : Trial ρ₀) (z : V → Sew.Tag) {U W : Finset E}


theorem blank_read {I J : Type} [Fintype I] [DecidableEq I] [IsEmpty I]
    [Fintype J] [IsEmpty J] (u : J → I × I) (w : I → Sew.Tag) :
    Sew.read S u w = 1 := by
  have h : body S u (Sew.seq _) = 0 := by
    simp [body,Sew.flow]
    ext i j
    simp [diagonal_apply,Transition.cost,Transition.bias]
  have b : Sew.pad S w = 1 := by
    ext i j
    rw [Marks.each,Matrix.one_apply,Subsingleton.elim i j]
    simp
  rw [Sew.read,h,b]
  simp [complexify,Matrix.trace]

theorem raw_empty : raw g A ∅ S z = 1 := by
  let : IsEmpty ↥(keys g A ∅) := ⟨fun v => by simpa [keys] using v.2⟩
  exact blank_read S _ _

def dyad (i : E) := raw g ∅ {i} S z

theorem pieces : raw g ∅ Y S z = ∏ i ∈ Y, dyad g S z i := by
  induction Y using Finset.induction_on with
  | empty => rw [raw_empty,prod_empty]
  | @insert i Y hi ih =>
    have h : Disjoint ({i}:Finset E) Y := disjoint_singleton_left.mpr hi
    have d := separate g ∅ h (fun _ _ t => (notMem_empty _ t).elim)
    rw [prod_insert hi,← singleton_union,raw_union _ _ _ _ h d,ih]
    rfl

end Shard
end HH
