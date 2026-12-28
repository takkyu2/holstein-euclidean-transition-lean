module

public import Holstein.MarksFlip

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Marks

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period

variable {m K N : ℕ} {W V E : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype E]


theorem graph_flip (R : Run) (g : E → V × V) (x : V → Tri.Spin N) (u : ℂ) :
    graph R g (Tri.flip N ∘ x) u = graph R g x u := by
  rw [graph,graph,Sew.read,rel_heat (change (exchange V R.m)),pad_flip,rel_scale]
  change trace (_ * NormedSpace.exp ((-R.time) •
    complexify (rel (change (exchange V R.m)) (body R g (seq _))))) = _
  rw [body_flip,← Sew.reading]

theorem equivariant {Y F : Type} [Fintype Y] [DecidableEq Y] [Fintype F]
    (R : Trial ρ₀) (e : Y ≃ V) (r : F ≃ E) {g : E → V × V} {k : F → Y × Y}
    (h : ∀ i, Match e (k i) (g (r i))) (x : V → Tri.Spin N) (u : ℂ) :
    graph R g x u = graph R k (x ∘ e) u :=
  read_name R e r _ h

theorem shift {d L : ℕ} [NeZero L] (R : Trial ρ₀) (x : Tri.Config d N L)
    (v : Z8.Box d L) (u : ℂ) :
    graph R (streets d L) (Wall.shiftSite v x) u = graph R (streets d L) x u := by
  symm
  exact equivariant R (Equiv.addLeft v) (Equiv.prodCongr (Equiv.addLeft v) (Equiv.refl _))
    (fun i => Or.inl (by simp [streets,add_assoc])) x u

end Marks
end HH
