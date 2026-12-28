module

public import Holstein.JoinFaces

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


variable (l h : Bool) (z : V → Sew.Tag) (w : W → Sew.Tag)

theorem amplitude (p : 0 < S.t) : 0 ≤ S.time*S.t := by
  have t := S.D.positive
  have q := J_pos
  unfold Trial.time spinBeta size
  positivity

theorem sync_seam (t : 0 < S.t) :
    Fold.seam (face S l a g p z) (face S h b k q w) =
      (S.time*S.t) • complexify (∑ i, acrossCells S l h a b (p i) (q i)) := by
  rw [Fold.seam,← matching S a b p q l h,sum_real,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [face]
  rw [Fold.twin_real,Real.mul_self_sqrt (amplitude S t),sync]

theorem sync_join (t : 0 < S.t) :
    Fold.join (face S l a g p z) (face S h b k q w) =
      (-S.time) • complexify (Join.core S l h a b g k p q) := by
  rw [Fold.join,sync_seam _ _ _ _ _ _ _ _ _ _ _ t]
  change Fold.twin ((-S.time) • complexify (body S g a)) (1:COp (Space S W)) +
    Fold.twin (1:COp (Space S V)) ((-S.time) • complexify (body S k b)) + _ = _
  have c {I : Type} (r : ℝ) (A : Op I) :
      complexify (r • A) = r • complexify A := by
    ext i j;simp [complexify,Complex.real_smul]
  rw [sync_main,Join.core,complex_sub,c,smul_sub,smul_smul,neg_mul,neg_smul,neg_smul,sub_neg_eq_add]

theorem reflect (t : 0 < S.t) :
    Fold.pairTrace (face S l a g p z) (face S h b k q w) =
      stitched S l h a b g k p q (tint (!l) z) (tint h w) := by
  rw [Fold.pairTrace,sync_probes,sync_join _ _ _ _ _ _ _ _ _ _ _ t]
  rfl

end Join
end HH
