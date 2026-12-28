module

public import Holstein.SewCoord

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


def names (m : ℕ) (e : V ≃ W) : Atom V m ≃ Atom W m :=
  Equiv.prodCongr e (Equiv.refl _)

def Match (e : V ≃ W) (i : V × V) (j : W × W) :=
  j = (e i.1,e i.2) ∨ j = (e i.2,e i.1)

theorem bridge_swap (R : Trial ρ₀) (o : Layout (Atom V R.m)) (v w : V) :
    bridge R o v w = bridge R o w v := by
  have f (b : Bool) :
      (∑ j : Fin R.m, hopMode R.K o (v,b,j) (w,!b,j)) =
       ∑ j : Fin R.m, hopMode R.K o (w,!b,j) (v,b,j) :=
    sum_congr rfl fun _ _ => hop_swap _ _ _ _
  simp only [bridge,Fintype.sum_bool,f,Bool.not_false,Bool.not_true]
  rw [add_comm]

theorem home_name (R : Trial ρ₀) (o : Layout (Atom W R.m)) (e : V ≃ W) (v : V) :
    rel (change (names R.m e)) (home R o (e v)) =
      home R (o.pull (names R.m e).toEmbedding) v := by
  rw [home,home,rel_sum]
  exact sum_congr rfl fun i _ => change_hop (names R.m e) o (v,left i) (v,right i)

theorem bridge_name (R : Trial ρ₀) (o : Layout (Atom W R.m)) (e : V ≃ W) (v w : V) :
    rel (change (names R.m e)) (bridge R o (e v) (e w)) =
      bridge R (o.pull (names R.m e).toEmbedding) v w := by
  simp only [bridge,rel_sum]
  exact sum_congr rfl fun b _ => sum_congr rfl fun j _ =>
    change_hop (names R.m e) o (v,b,j) (w,!b,j)

theorem flow_name (R : Trial ρ₀) (o : Layout (Atom W R.m)) (e : V ≃ W) (d : E ≃ F)
    {g : E → V × V} {f : F → W × W} (a : ∀ i, Match e (g i) (f (d i))) :
    rel (change (names R.m e)) (flow R f o) =
      flow R g (o.pull (names R.m e).toEmbedding) := by
  rw [flow,flow,rel_plus,rel_sum,rel_sum]
  congr 1
  · exact (Fintype.sum_equiv e _ _ fun v => (home_name R o e v).symm).symm
  symm
  refine Fintype.sum_equiv d _ _ fun i => ?_
  rcases a i with h|h
  · rw [h]; exact (bridge_name R o e _ _).symm
  rw [h,bridge_swap]
  exact (bridge_name R o e _ _).symm

end Sew
end HH
