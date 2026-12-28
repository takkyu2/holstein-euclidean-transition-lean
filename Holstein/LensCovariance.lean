module

public import Holstein.LensStreets

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Marks
variable {ρ₀ : Option Bool} {m n N K : ℕ}
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (R : Trial ρ₀) (g : E → V × V) (o : Layout (Atom V R.m))
variable (w : Picks R V) (x : V → Tri.Spin N) (v : ℝ)
    (τ : Equiv.Perm (Site (Fin R.m))) (f : Tri.Spin N → Tri.Spin N)

def Retains (R : Trial ρ₀) (v : ℝ) (τ : Equiv.Perm (Site (Fin R.m)))
    (f : Tri.Spin N → Tri.Spin N) (u : Tri.Spin N) :=
  ∀ i j : Basis (Fin R.m) R.K,
    Port.full R.m R.K R.D (f u).1 (v/slope R.D) (Tri.arg (f u).2)
      (change τ i) (change τ j) =
    Port.full R.m R.K R.D u.1 (v/slope R.D) (Tri.arg u.2) i j

omit [DecidableEq V] in
theorem pad_sym (h : ∀ l, Retains R v τ f (x l)) :
    rel (change (onSites V τ))
      (Sew.pad R (observe R v (Option.map τ ∘ w) (f ∘ x))) =
      Sew.pad R (observe R v w x) := by
  ext i j
  rw [rel_at,Marks.each,Marks.each]
  refine prod_congr rfl fun l _ => ?_
  have c (i : Space R V) : Period.split R V (change (onSites V τ) i) l =
      change τ (Period.split R V i l) := rfl
  simp only [observe,view,styleU,style,Function.comp_apply,Sew.Tag.selected,decode_encode,
    sensor_apply,c,gate_name]
  exact congrArg (_ * ·) (h l _ _)

theorem relabel (h : ∀ l, Retains R v τ f (x l)) (s : Preserves R g τ) :
    Sew.read R g (observe R v (Option.map τ ∘ w) (f ∘ x)) =
      Sew.read R g (observe R v w x) := by
  rw [Sew.read,rel_heat (change (onSites V τ)),pad_sym R w x v τ f h,rel_scale]
  change trace (_ * NormedSpace.exp ((-R.time) •
    complexify (rel (change (onSites V τ)) (body R g (seq _))))) = _
  rw [s,← Sew.reading]

theorem half (R : Trial ρ₀) (w : Picks R V) :
    Sew.read R g (observe R v w (Tri.turn N ∘ x)) = Sew.read R g (observe R v w x) := by
  rw [← phase_lock R g (observe R v w x) π,read_eq,read_eq]
  simp only [Marks.each,Function.comp_apply,observe,view,Marks.half_turn R R.D]
  rfl

end Lens
end HH
