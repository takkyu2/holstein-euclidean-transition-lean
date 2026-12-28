module

public import Holstein.JoinSeam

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


def scaled {Y : Type} (x : ℂ) (a : Fold.Side Y) : Fold.Side Y :=
  {a with probe := x • a.probe}

theorem pair_scale {Y : Type} [Fintype Y] (x y : ℂ) (a b : Fold.Side Y) :
    Fold.pairTrace (scaled x a) (scaled y b) =
      conj x * y * Fold.pairTrace a b := by
  have j : Fold.twin (x • a.probe) (y • b.probe) =
      (conj x * y) • Fold.twin a.probe b.probe := by
    ext i k
    simp only [Fold.twin,of_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
    ring
  change trace (Fold.twin (x • a.probe) (y • b.probe) * NormedSpace.exp (Fold.join a b)) = _
  rw [j,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Fold.pairTrace]

theorem uncut (z : V → Sew.Tag) (w : W → Sew.Tag) (t : 0 < S.t) :
    Fold.pairTrace (face S true a g p z) (face S false b k q w) =
      Sew.read S (attached g k p q) (Sum.elim z w) := by
  rw [reflect _ _ _ _ _ _ _ _ _ _ _ t,link S a b];rfl

theorem raw (x : V ⊕ W → Tri.Spin m) (u : ℂ) (t : 0 < S.t) :
    Fold.pairTrace (face S true a g p (Period.styleU S.D u ∘ x ∘ Sum.inl))
      (face S false b k q (Period.styleU S.D u ∘ x ∘ Sum.inr)) =
      Marks.graph S (attached g k p q) x u := by
  rw [uncut _ _ _ _ _ _ _ _ _ t,Marks.graph]
  congr 1
  funext i;cases i <;> rfl

end Join
end HH
