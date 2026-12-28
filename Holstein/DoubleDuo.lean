module

public import Holstein.BendDouble
public import Holstein.BoardMany

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard.Board

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (M : Board V E)
    (b : Bool) {I J : Finset V} (A : Finset V) (d : Disjoint I J)
variable (B : Finset V) (S : Trial ρ₀) (z : V → Sew.Tag)


def twins (I : Finset V) (A B : Finset V) (S : Trial ρ₀) (z : V → Sew.Tag) :=
  duet S b b (M.graph b I A) (M.graph b I B)
    (Bend.repeatPort (M.wireAt b I A)) (Bend.repeatPort (M.wireAt b I B))
    (M.dye b I A (tint (!b) z)) (M.dye b I B (tint b z))

def twicePorts :=
  (Equiv.sumProdDistrib _ _ Bool).symm.trans (Equiv.prodCongr (M.gp b d) (Equiv.refl Bool))

include d in
theorem halves :
    M.twins b (I ∪ J) A B S z = M.twins b I A B S z * M.twins b J A B S z := by
  have v (T : Finset V) (i) :
      Bend.repeatPort (M.wireAt b (I ∪ J) T) (M.twicePorts b d i) =
        M.vp b T d (Lock.halves (Bend.repeatPort (M.wireAt b I T))
          (Bend.repeatPort (M.wireAt b J T)) i) := by
    cases i <;> rfl
  rw [twins,Join.rename S _ _ _ _ b b _ _ (M.vp b A d) (M.vp b B d)
    (M.ep b d) (M.ep b d) (M.twicePorts b d)
    (M.match_inner b A d) (M.match_inner b B d) (v A) (v B),match_dye,match_dye,Lock.product]
  rfl

theorem twin_many (I : Finset V) :
    M.twins b I A B S z = ∏ v ∈ I, M.twins b {v} A B S z := by
  induction I using Finset.induction_on with
  | empty =>
    let : IsEmpty ↥(M.pool b ∅ A) := ⟨fun i => notMem_empty _ (mem_filter.mp i.2).2.2⟩
    let : IsEmpty ↥(M.pool b ∅ B) := ⟨fun i => notMem_empty _ (mem_filter.mp i.2).2.2⟩
    let : IsEmpty ↥(M.inner b ∅) := ⟨fun i => notMem_empty _ (mem_filter.mp i.2).2.2.2⟩
    let : IsEmpty ↥(M.wires b ∅) := ⟨fun i => notMem_empty _ (mem_filter.mp i.2).2⟩
    rw [twins,Board.idle,blank_read,blank_read,mul_one,prod_empty]
  | @insert i I h ih =>
    rw [prod_insert h,← singleton_union,halves _ _ _ (disjoint_singleton_left.mpr h),ih]

end Shard.Board
end HH
