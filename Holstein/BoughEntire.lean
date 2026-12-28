module

public import Holstein.BoughRaised

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Bough

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard
variable {ρ₀ : Option Bool}
variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)
variable (S : Trial ρ₀) (z : V → Sew.Tag) (q : E → ℂ) {U W : Finset E}

variable {q₀ : ℂ → E → ℂ} (p : ∀ i, Differentiable ℂ (fun w => q₀ w i))
include p

theorem draw_diff :
    Differentiable ℂ (fun w => draw g A Y S z (q₀ w)) := by
  let o := seq (Atom ↥(keys g A Y) S.m)
  let Q := fun w (i : ↥Y) => q₀ w i
  have d : Differentiable ℂ (fun w => Bend.matrix S (edge g A Y) (Q w) o) := by
    have h : Differentiable ℂ (fun w => Bend.sumHop S (edge g A Y) (Q w) o) := by
      unfold Bend.sumHop Bend.channel Bend.changeHop
      refine Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun _ _ =>
        Differentiable.fun_sum fun _ _ => Differentiable.fun_sum fun r _ =>
        Differentiable.fun_sum fun _ _ => ?_
      have a := p i.1
      unfold Bend.pulse Q
      fun_prop
    exact (differentiable_const _).add (h.const_smul (S.time*S.t))
  exact Product.heat_diff (Sew.pad S (tags g A Y z)) d

omit [DecidableEq V] [DecidableEq E] in
theorem toll_diff (D : Book ρ₀) (i : E) :
    Differentiable ℂ (fun w => toll g D z (q₀ w) i) := by
  have h := p i
  unfold toll price
  split <;> fun_prop

theorem bare_diff [Fintype E] :
    Differentiable ℂ (fun w => bare g A S z (q₀ w)) := by
  have t (W : Finset E) : Differentiable ℂ (fun w => ∏ i ∈ W, toll g S.D z (q₀ w) i) := by
    induction W using Finset.induction_on with
    | empty => simp only [prod_empty];exact differentiable_const _
    | @insert i W hi ih => simp only [prod_insert hi];exact (toll_diff g z p S.D i).mul ih
  exact (draw_diff g A _ S z p).mul (t _)

theorem entire [Fintype E] :
    Differentiable ℂ (fun w => mob (fun B => bare g B S z (q₀ w)) A) := by
  unfold mob
  exact Differentiable.fun_sum fun B _ => (bare_diff g B S z p).const_mul _

end Bough
end HH
