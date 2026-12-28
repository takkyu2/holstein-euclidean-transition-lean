module

public import Holstein.JoinChannels
public import Holstein.JoinConj

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Join

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (a : Layout (Atom V S.m)) (b : Layout (Atom W S.m))
variable (g : E → V × V) (k : F → W × W) (p : G → V) (q : G → W)


def face (S : Trial ρ₀) (l : Bool) (a : Layout (Atom V S.m))
    (g : E → V × V) (p : G → V) (z : V → Sew.Tag) : Fold.Side (Leads G S.m) where
  state := Space S V
  bulk := (-S.time) • complexify (body S g a)
  arm i := √(S.time*S.t) • complexify (endOf S a l p i)
  probe := Sew.pad S (tint l z)

theorem sync {I J : Type} (A : Op I) (B : Op J) :
    Fold.twin (complexify A) (complexify B) = complexify (tensor A B) := by
  ext i j
  simp only [Fold.twin,complexify,map_apply,tensor,of_apply,Complex.conj_ofReal,Complex.ofReal_mul]

theorem sync_main {I J : Type} [DecidableEq I] [DecidableEq J] (A : Op I) (B : Op J) (c : ℝ) :
    Fold.twin (c • complexify A) (1:COp J) + Fold.twin (1:COp I) (c • complexify B) =
      c • complexify (apart A B) := by
  rw [apart,cplus,← sync,← sync,cIdentity,cIdentity]
  ext i j
  simp only [Fold.twin,of_apply,Matrix.smul_apply,Matrix.add_apply,Complex.real_smul,
    map_mul,Complex.conj_ofReal]
  ring

variable (l h : Bool) (z : V → Sew.Tag) (w : W → Sew.Tag)

omit [Fintype G] in
theorem sync_probes :
    Fold.twin (face S l a g p z).probe (face S h b k q w).probe =
      box (Sew.pad S (tint (!l) z)) (Sew.pad S (tint h w)) := by
  ext i j
  exact congrArg (· * Sew.pad S (tint h w) i.2 j.2) (bar_tint S z l i.1 j.1)

end Join
end HH
