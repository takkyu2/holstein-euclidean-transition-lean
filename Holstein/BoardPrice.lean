module

public import Holstein.BoardGlue

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard.Board

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (M : Board V E)
    (b : Bool) (I A : Finset V)
variable (B : Finset V)
variable (S : Trial ρ₀) (z : V → Sew.Tag)


def bill (D : Book ρ₀) (z : V → Sew.Tag) :=
  (∑ i ∈ M.inner b I, basic M.g D (tint (!b) z) i) +
  (∑ i ∈ M.inner b I, basic M.g D (tint b z) i) +
  ∑ i : ↥(M.wires b I), repeats (M.wireAt b I A) (M.wireAt b I B) i *
    Replica.gain D false (tint (!b) z (M.port b i.1)) (tint b z (M.port b i.1))

def standardFee (D : Book ρ₀) (z : V → Sew.Tag) : ℂ := exp (M.bill b I A B D z)

theorem fee_eq (D : Book ρ₀) :
    M.standardFee b I A B D z =
      (exp (Replica.price D (M.graph b I A) (M.dye b I A (tint (!b) z)) +
            Replica.price D (M.graph b I B) (M.dye b I B (tint b z)) +
            echoPrice D (M.wireAt b I A) (M.wireAt b I B) (M.dye b I A (tint (!b) z))
              (M.dye b I B (tint b z))) : ℝ) := by
  simp only [standardFee,bill,core_fee,echoPrice,at_wire]

def Stable := ∀ i ∈ M.rim, M.port b i ∈ A ↔ M.port b i ∈ B

theorem port_key (h : M.Stable b A B) (i : ↥(M.wires b I)) :
    (M.wireAt b I A i).val = (M.wireAt b I B i).val := by
  have e := h i.1 (mem_filter.mp i.2).1
  unfold port at e
  simp only [wireAt,key,e]

theorem equal_fee {C F : Finset V} (D : Book ρ₀) (a : M.Stable b A C) (c : M.Stable b B F) :
    M.standardFee b I A B D z = M.standardFee b I C F D z := by
  have d (i j : ↥(M.wires b I)) :
      (M.wireAt b I A j,M.wireAt b I B j) = (M.wireAt b I A i,M.wireAt b I B i) ↔
      (M.wireAt b I C j,M.wireAt b I F j) = (M.wireAt b I C i,M.wireAt b I F i) := by
    simp only [Prod.mk.injEq,← Subtype.val_inj,M.port_key b I A C a,M.port_key b I B F c]
  simp only [standardFee,bill,repeats,copies,d]

end Shard.Board
end HH
