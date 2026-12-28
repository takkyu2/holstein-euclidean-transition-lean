module

public import Holstein.SewRelay

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sew

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay

variable {W X V : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] {K m : ℕ}
variable {E F : Type} [Fintype E] [Fintype F]


def Limited (n : ℕ) (g : E → Arc V) : Prop :=
  ∀ i, ∃ j : Fin (n+1), (g i).amp = (j.val : ℝ)

abbrev Catalogue (n : ℕ) (V E : Type) :=
  {g : E → Arc V // distinct g ∧ Limited n g}

def code {n : ℕ} (b : Catalogue n V E) (i : E) : V × V × Bool × Fin (n+1) :=
  ((b.val i).src,(b.val i).dst,(b.val i).direct,(b.property.2 i).choose)

omit [Fintype V] [DecidableEq V] in
theorem same_arc {x y : Arc V} (s : x.src = y.src) (d : x.dst = y.dst)
    (e : x.direct = y.direct) (a : x.amp = y.amp) : x = y := by
  cases x;cases y;simp_all

instance finiteCatalogue (n : ℕ) (V E : Type) [Fintype V] [Fintype E] :
    Finite (Catalogue n V E) := by
  refine Finite.of_injective code ?_
  intro a b h
  refine Subtype.ext (funext fun i => ?_)
  have f := congrFun h i
  simp only [code,Prod.mk.injEq] at f
  exact same_arc f.1 f.2.1 f.2.2.1 (by
    rw [(a.property.2 i).choose_spec,(b.property.2 i).choose_spec,f.2.2.2])

def Uniform (R : Trial ρ₀) (n : ℕ) (B ε : ℝ) : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E], Fintype.card V ≤ n →
    Fintype.card E ≤ n → ∀ g : E → Arc V, distinct g → Limited n g → Ready R.D R.m R.K R.t B ε g

theorem move_ready (e : V ≃ W) (d : E ≃ F) (g : F → Arc W) {D : Book ρ₀} {t B ε : ℝ}
    (v : Ready D m K t B ε (pullArcs e d g)) : Ready D m K t B ε g := by
  intro r a u θ w b c
  rw [raw_name e d g,ideal_name e d g]
  exact v _ _ _ _ _ (fun i => b (e i)) (fun i => c (e i))

end Sew
end HH
