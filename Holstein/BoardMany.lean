module

public import Holstein.BoardDuo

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


theorem idle {X Y F H G : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype F] [Fintype H] [Fintype G] [IsEmpty G]
    (g : F → X × X) (k : H → Y × Y) (p : G → X) (q : G → Y)
    (y : X → Sew.Tag) (w : Y → Sew.Tag) :
    duet S b b g k p q y w = Sew.read S g y * Sew.read S k w := by
  rw [duet,stitched,Join.core,Fintype.sum_empty,smul_zero,sub_zero,stat_pair]
  rfl

theorem empty : M.duo b ∅ A B S z = 1 := by
  let : IsEmpty ↥(M.pool b ∅ A) := ⟨fun i => notMem_empty _ (mem_filter.mp i.2).2.2⟩
  let : IsEmpty ↥(M.pool b ∅ B) := ⟨fun i => notMem_empty _ (mem_filter.mp i.2).2.2⟩
  let : IsEmpty ↥(M.inner b ∅) := ⟨fun i => notMem_empty _ (mem_filter.mp i.2).2.2.2⟩
  let : IsEmpty ↥(M.wires b ∅) := ⟨fun i => notMem_empty _ (mem_filter.mp i.2).2⟩
  rw [duo,idle,blank_read,blank_read,mul_one]

theorem many (I : Finset V) :
    M.duo b I A B S z = ∏ v ∈ I, M.duo b {v} A B S z := by
  induction I using Finset.induction_on with
  | empty => rw [empty,prod_empty]
  | @insert i I h ih =>
    rw [prod_insert h,← singleton_union,divide _ _ _ (disjoint_singleton_left.mpr h),ih]

end Shard.Board
end HH
