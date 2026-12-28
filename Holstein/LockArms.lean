module

public import Holstein.LockPair

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lock

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Transition Relay Sew Join

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (a : Layout (Atom V S.m)) (b : Layout (Atom W S.m))
variable (g : E → V × V) (k : F → W × W) (p : G → V) (q : G → W)
variable {Y : Type} [Fintype Y] [DecidableEq Y]
    {U T B : Type} [Fintype U] [Fintype T] [Fintype B]
    (c : Layout (Atom X S.m)) (d : Layout (Atom Y S.m))
    (u : U → X × X) (v : T → Y × Y) (x : B → X) (y : B → Y)
    (l : Bool)


theorem parities :
    tensor (Join.P (Atom V S.m) S.K) (Join.P (Atom W S.m) S.K) =
      diagonal (bits S V W).total := by
  rw [Join.P,Join.P,Macro.ten_diag];rfl

theorem lefts (s : Atom V S.m) (t : Atom W S.m) (r γ : Bool) :
    rel (jointState S V W X Y)
      (tensor (arm S.K (both a c) l (L X s) r γ) (arm S.K (both b d) l (L Y t) r γ)) =
      tensor (tensor (arm S.K a l s r γ) (arm S.K b l t r γ))
        (if l then diagonal (bits S X Y).total else 1) := by
  rw [interleave,stack,stack,arm_L,arm_L,rearrange]
  cases l <;> simp only [Bool.false_eq_true,↓reduceIte,Macro.ten_one,parities]

theorem rights (s : Atom X S.m) (t : Atom Y S.m) (r γ : Bool) :
    rel (jointState S V W X Y)
      (tensor (arm S.K (both a c) l (R V s) r γ) (arm S.K (both b d) l (R W t) r γ)) =
      tensor (if l then 1 else diagonal (bits S V W).total)
        (tensor (arm S.K c l s r γ) (arm S.K d l t r γ)) := by
  rw [interleave,stack,stack,arm_R,arm_R,rearrange]
  cases l <;> simp only [Bool.false_eq_true,↓reduceIte,Macro.ten_one,parities]

theorem across_left (s : V) (t : W) :
    rel (jointState S V W X Y)
      (acrossCells S l l (both a c) (both b d) (.inl s) (.inl t)) =
      tensor (acrossCells S l l a b s t) (if l then diagonal (bits S X Y).total else 1) := by
  simp only [acrossCells,Join.joint,rel_sum,sum_left]
  refine sum_congr rfl fun z _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun γ _ => ?_
  exact lefts S a b c d l (s,z,j) (t,Bridge.chip (xor l l) z,j) r γ

theorem across_right (s : X) (t : Y) :
    rel (jointState S V W X Y)
      (acrossCells S l l (both a c) (both b d) (.inr s) (.inr t)) =
      tensor (if l then 1 else diagonal (bits S V W).total) (acrossCells S l l c d s t) := by
  simp only [acrossCells,Join.joint,rel_sum,sum_right]
  refine sum_congr rfl fun z _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun γ _ => ?_
  exact rights S a b c d l (s,z,j) (t,Bridge.chip (xor l l) z,j) r γ

end Lock
end HH
