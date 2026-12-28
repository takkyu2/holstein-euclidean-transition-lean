module

public import Holstein.SewRename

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


omit [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V] in
theorem rel_minus (e : V ≃ W) (A B : Op W) : rel e (A-B) = rel e A - rel e B := rfl

omit [DecidableEq W] [DecidableEq V] in
theorem cost_name (e : V ≃ W) (s : State V K) :
    Transition.cost (change e s) = Transition.cost s := by
  exact (Fintype.sum_equiv e _ _ fun v => by rw [change_here]).symm

omit [DecidableEq W] [DecidableEq V] in
theorem bias_name (e : V ≃ W) (h : ℝ) (s : State V K) :
    Transition.bias h (change e s) = Transition.bias h s := by
  unfold Transition.bias
  congr 1
  exact (Fintype.sum_equiv e _ _ fun v => by rw [change_here]).symm

theorem body_name (R : Trial ρ₀) (o : Layout (Atom W R.m)) (e : V ≃ W) (d : E ≃ F)
    {g : E → V × V} {f : F → W × W} (a : ∀ i, Match e (g i) (f (d i))) :
    rel (change (names R.m e)) (body R f o) =
      body R g (o.pull (names R.m e).toEmbedding) := by
  simp only [body,rel_minus,rel_scale,rel_diagonal,cost_name,bias_name,flow_name R o e d a]

omit [DecidableEq W] [DecidableEq V] in
theorem pad_name (R : Trial ρ₀) (e : V ≃ W) (z : W → Tag) :
    rel (change (names R.m e)) (pad R z) = pad R (z ∘ e) := by
  ext i j
  simp only [pad,tested,rel_at,pack_apply,Function.comp_apply]
  have b (x : Space R V) (v : V) :
      (joinSites W R.m R.K).symm (change (names R.m e) x) (e v) =
        (joinSites V R.m R.K).symm x v := by
    funext a
    exact change_here (names R.m e) x (v,a)
  exact (Fintype.prod_equiv e _ _ fun v => by rw [b,b]).symm

theorem read_name (R : Trial ρ₀) (e : V ≃ W) (d : E ≃ F) (z : W → Tag)
    {g : E → V × V} {f : F → W × W} (a : ∀ i, Match e (g i) (f (d i))) :
    read R f z = read R g (z ∘ e) := by
  rw [read,rel_heat (change (names R.m e)),pad_name,rel_scale]
  change trace (_ * NormedSpace.exp ((-R.time) •
    complexify (rel (change (names R.m e)) (body R f (seq _))))) = _
  rw [body_name _ _ _ _ a,← reading]

end Sew
end HH
