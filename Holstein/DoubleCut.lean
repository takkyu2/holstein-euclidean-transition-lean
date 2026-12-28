module

public import Holstein.DoublePanel
public import Holstein.BendSeam

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard.Board

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (M : Board V E)
    (A B : Finset V) (S : Trial ρ₀) (z : V → Sew.Tag)


def unionGraph :=
  attached (M.graph true M.centers A) (M.graph false M.centers B)
    (M.allPort true A) (M.allPort false B)

def bankMap (h : M.Agree true M.centers A B) :=
  Equiv.sumCongr (liftEq (M.same_pool true M.centers A B h)) (Equiv.refl ↥(M.pool false M.centers B))

theorem match_zero {X Y : Type} (e : X ≃ Y) (v : X × X) (w : Y × Y)
    (h : Match e v w) : Bend.Aligned e v w 0 0 :=
  h.imp (fun i => ⟨i,rfl⟩) (fun i => ⟨i,neg_zero.symm⟩)

theorem paired (q : ↥M.rim → ℂ) (t : 0 < S.t) (h : M.Agree true M.centers A B) :
    Fold.pairTrace (M.armed A S z q) (Fold.padRight (M.panel false B S z)) =
    Bend.entry S (M.joinGraph B) (Bend.extra q)
      (Sum.elim (M.dye true M.centers B z) (M.dye false M.centers B z)) := by
  have j (i) : Bend.Aligned (M.bankMap A B h) (M.unionGraph A B i)
      (M.joinGraph B (Equiv.refl _ i)) (Bend.extra q i) (Bend.extra q (Equiv.refl _ i)) := by
    rcases i with (i|i)|i
    · apply match_zero
      have a := M.same_graph true M.centers A B h i
      rcases a with y|y
      · exact Or.inl (congrArg (fun k => (Sum.inl k.1,Sum.inl k.2)) y)
      exact Or.inr (congrArg (fun k => (Sum.inl k.1,Sum.inl k.2)) y)
    · exact Or.inl ⟨rfl,rfl⟩
    refine Or.inl ⟨Prod.ext ?_ rfl,rfl⟩
    exact congrArg Sum.inl (M.same_wire true M.centers A B h (liftEq (M.all_wires true) i))
  rw [armed,panel,panel,Bend.cut _ _ _ _ _ _ _ _ _ _ t,
    Bend.rename S _ (Equiv.refl _) j]
  refine congrArg (Bend.entry S (M.unionGraph A B) (Bend.extra q)) ?_
  funext i;cases i <;> rfl

end Shard.Board
end HH
