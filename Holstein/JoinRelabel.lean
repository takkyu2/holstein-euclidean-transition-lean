module

public import Holstein.JoinNames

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
variable {Y U T B : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [Fintype T] [Fintype B]
    (l h : Bool) (z : V → Sew.Tag) (w : W → Sew.Tag)
    (e : X ≃ V) (f : Y ≃ W)


abbrev duet (S : Trial ρ₀) (l h : Bool)
    (g : E → V × V) (k : F → W × W) (p : G → V) (q : G → W)
    (z : V → Sew.Tag) (w : W → Sew.Tag) :=
  stitched S l h (seq _) (seq _) g k p q z w

variable (i : U ≃ E) (j : T ≃ F) (r : B ≃ G)
    {u : U → X × X} {v : T → Y × Y} {x : B → X} {y : B → Y}

theorem map_core (s : ∀ t, Match e (u t) (g (i t))) (t : ∀ a, Match f (v a) (k (j a)))
    (α : ∀ a, p (r a) = e (x a)) (β : ∀ a, q (r a) = f (y a)) :
    rel (mapped S e f) (Join.core S l h a b g k p q) =
      Join.core S l h (a.pull (names S.m e).toEmbedding) (b.pull (names S.m f).toEmbedding)
        u v x y := by
  rw [Join.core,Join.core,rel_minus,rel_scale,rel_sum]
  have d : rel (mapped S e f) (apart (body S g a) (body S k b)) =
      apart (body S u (a.pull (names S.m e).toEmbedding))
        (body S v (b.pull (names S.m f).toEmbedding)) := by
    rw [mapped,rel_apart,body_name S _ e i s,body_name S _ f j t]
  rw [d]
  congr 2
  symm
  refine Fintype.sum_equiv r _ _ fun a => ?_
  rw [α,β,ports_name]

theorem rename (s : ∀ t, Match e (u t) (g (i t))) (t : ∀ a, Match f (v a) (k (j a)))
    (α : ∀ a, p (r a) = e (x a)) (β : ∀ a, q (r a) = f (y a)) :
    duet S l h g k p q z w = duet S l h u v x y (z ∘ e) (w ∘ f) := by
  rw [duet,stitched,stat_rel (mapped S e f),map_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t α β]
  rw [mapped,rel_box,pad_name,pad_name]
  exact rearrange _ _ _ _ _ _ _ _ _ _ _ _ _

end Join
end HH
