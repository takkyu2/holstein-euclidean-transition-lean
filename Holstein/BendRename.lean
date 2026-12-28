module

public import Holstein.BendLayout

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bend

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀)


omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem rename_real (e : V ≃ W) (A : Op W) :
    rel e (complexify A) = complexify (rel e A) := rfl

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem rename_add (e : V ≃ W) (A B : COp W) : rel e (A+B) = rel e A + rel e B := rfl

theorem rename_arrow (e : V ≃ W) (o : Layout W) (x y : V) (r γ : Bool) :
    rel (change e) (arrow K o (e x) (e y) r γ) = arrow K (o.pull e.toEmbedding) x y r γ := by
  cases r <;> simp only [arrow,ite_true,Bool.false_eq_true,ite_false,rel_mul,rel_T,change_mode]

theorem rename_channel (e : V ≃ W) (o : Layout (Atom W S.m)) (x y : V) (u : ℂ) :
    rel (change (names S.m e)) (channel S o (e x) (e y) u) =
    channel S (o.pull (names S.m e).toEmbedding) x y u := by
  simp only [channel,changeHop,rel_sum,rel_scale,rename_real]
  exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun γ _ => congrArg (fun A => (pulse u r-1) • complexify A)
      (rename_arrow (names S.m e) o (x,b,j) (y,!b,j) r γ)

def Aligned (e : V ≃ W) (a : V × V) (b : W × W) (x y : ℂ) :=
  b = (e a.1,e a.2) ∧ y = x ∨ b = (e a.2,e a.1) ∧ y = -x

variable (e : V ≃ W) (d : E ≃ F) {g : E → V × V} {f : F → W × W}
  {q : E → ℂ} {r : F → ℂ} (h : ∀ i, Aligned e (g i) (f (d i)) (q i) (r (d i)))
include h

theorem rename_matrix (o : Layout (Atom W S.m)) :
    rel (change (names S.m e)) (matrix S f r o) =
      matrix S g q (o.pull (names S.m e).toEmbedding) := by
  have m : ∀ i, Match e (g i) (f (d i)) :=
    fun i => (h i).imp And.left And.left
  rw [matrix,matrix,rename_add,rel_scale,rename_real,body_name S _ _ _ m,rel_scale]
  congr 2
  rw [sumHop,sumHop,rel_sum]
  symm
  refine Fintype.sum_equiv d _ _ fun i => ?_
  rcases h i with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b,rename_channel]
  rw [a,b,swap,rename_channel]

theorem rename (z : W → Sew.Tag) :
    entry S f r z = entry S g q (z ∘ e) := by
  rw [entry,rel_heat (change (names S.m e)),pad_name,rename_matrix _ _ _ h,← any_layout]

end Bend
end HH
