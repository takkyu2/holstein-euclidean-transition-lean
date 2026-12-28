module

public import Holstein.DrumQuiet

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Period Z8 Glow Globe
variable {L r R n m : ℕ} [NeZero L] {a x y z v w : Sites 2 L} {i : Fin 2}
    {A B : Finset (Roads 2 L)} {F G D : Glow.Field 2 L} {f g : Sites 2 L → ℝ}
    {l j o : List (Sites 2 L)} {X Y : Finset (Sites 2 L)}
    {U V : Glow.Field 2 L → ℝ} {h : Glow.Field 2 L → ℂ} {k t s : ℝ}
open Grove
variable {p : List (Token 2 L)} {b : ℕ} {α γ : Token 2 L} {S : Finset (Finset (Roads 2 L))}
open Wave
variable {Q : Glow.Field 2 L → ℝ} {H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ}

structure Scene (p : List (Token 2 L)) (S : Finset (Finset (Roads 2 L)))
    (k : ℝ) (Q U : Glow.Field 2 L → ℝ) : Prop where
  large : 3 ≤ L
  layout : Layout p
  stiff : cold k
  tree : Nested S
  pack : Packed p S
  stable : Profile (joint S) k (k/16) Q U
  elastic : ∃ R, 0 ≤ R ∧ Elastic U k R
  even : Twin U U
  sep : ∀ A, Clean S A → Separates A U

theorem along_joint (l : List (Sites 2 L)) (S : Finset (Finset (Roads 2 L))) :
    space (poles l) ≤ joint S := (layer_le l univ).trans (joint_le S)

theorem Scene.ready (s : Scene p S k Q U) (a : basis (poles l)) :
    Ready (poles l) U := by
  obtain ⟨_,h,e⟩ := s.elastic
  exact Drum.ready s.stable e h (along_joint _ _) a

theorem Scene.localize (s : Scene p S k Q U) (a : Spaced x y n)
    (c : Clear p n x) (d : Clear p n y) (q : Cap h 1) (m : Mirror h)
    (j : Quiet (pairBox x y (12*outer n)) h) :
    Normal n x y (avg (poles (band n x y)) U h) := by
  have v := s.ready a.valid
  refine ⟨q.after v,m.after q.cont v s.even,?_⟩
  have w := within S (pairBox x y (12*outer n))
  have t := (band_support s.large n x y).trans (span_in
    ((pair_up x y (by omega)).trans w))
  exact ((j.up w).after (s.sep _ (s.tree.clean _)) t v q.cont).up
    ((s.pack.sub c d (by omega)).trans (pair_up _ _ (by omega)))

def rotate (U : Glow.Field 2 L → ℝ) (n : ℕ) (x y : Sites 2 L) (u : Shifts L (n+1))
    (h : Glow.Field 2 L → ℂ) := avg (poles (band (n+1) x y)) U
      (fun v => signal (pitch n (x+u.val) (y+u.val) - pitch (n+1) x y) v * h v)

theorem Scene.rotate (s : Scene p S k Q U) (a : Spaced x y (n+1))
    (c : Clear p (n+1) x) (d : Clear p (n+1) y) {u : Shifts L (n+1)}
    (i : Normal n (x+u.val) (y+u.val) h) :
    Normal (n+1) x y (Drum.rotate U n x y u h) := by
  refine s.localize a c d (i.cap.twist _) ((mirror_signal _).mul i.sym) ?_
  have e := Loop.in_cube.mp u.property
  have b := outer_gap n
  have := a.large
  exact (pitch_diff (by omega) (by omega) (by omega) x y).mul
    (i.localize.up (pair_shift _ _ (by omega)))

theorem normal_sample {ι : Type} [Fintype ι] [Nonempty ι] {T : ι → Glow.Field 2 L → ℂ}
    (w : ∀ i, Normal n x y (T i)) : Normal n x y (sample T) :=
  ⟨sample_cap (fun i => (w i).cap),sample_mirror (fun i => (w i).sym),
    sample_quiet (fun i => (w i).localize)⟩

end Drum
end HH
