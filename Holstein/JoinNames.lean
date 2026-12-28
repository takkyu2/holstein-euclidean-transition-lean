module

public import Holstein.JoinGauge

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


theorem rel_ten {I J K M : Type} (e : I ≃ J) (f : K ≃ M) (A : Op J) (B : Op M) :
    rel (Equiv.prodCongr e f) (tensor A B) = tensor (rel e A) (rel f B) := rfl

theorem rel_box {I J K M : Type} (e : I ≃ J) (f : K ≃ M) (A : COp J) (B : COp M) :
    rel (Equiv.prodCongr e f) (box A B) = box (rel e A) (rel f B) := rfl

theorem rel_apart {I J K M : Type} [DecidableEq I] [DecidableEq J]
    [DecidableEq K] [DecidableEq M] (e : I ≃ J) (f : K ≃ M) (A : Op J) (B : Op M) :
    rel (Equiv.prodCongr e f) (apart A B) = apart (rel e A) (rel f B) := by
  rw [apart,apart,rel_plus,rel_ten,rel_ten]
  have i : rel e (1:Op J) = 1 := pull_one e
  have j : rel f (1:Op M) = 1 := pull_one f
  rw [i,j]

theorem change_arm (e : X ≃ V) (a : Layout V) (x : X) (r γ : Bool) :
    rel (change e) (arm K a l (e x) r γ) = arm K (a.pull e.toEmbedding) l x r γ := by
  rw [arm,change_line];rfl

def mapped (S : Trial ρ₀) (e : X ≃ V) (f : Y ≃ W) :=
  Equiv.prodCongr (change (I:=Ion S.K) (names S.m e)) (change (I:=Ion S.K) (names S.m f))

theorem ports_name (x : X) (y : Y) :
    rel (mapped S e f) (acrossCells S l h a b (e x) (f y)) =
      acrossCells S l h (a.pull (names S.m e).toEmbedding)
        (b.pull (names S.m f).toEmbedding) x y := by
  simp only [mapped,acrossCells,joint,rel_sum,rel_ten]
  refine sum_congr rfl fun u _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun γ _ => ?_
  exact congrArg₂ tensor (change_arm l (names S.m e) a (x,u,j) r γ)
    (change_arm h (names S.m f) b (y,Bridge.chip (xor l h) u,j) r γ)

end Join
end HH
