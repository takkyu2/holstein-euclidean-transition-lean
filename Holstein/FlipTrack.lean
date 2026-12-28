module

public import Holstein.FlipBundle

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Flip

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L} {i j : Fin d}
    {a r k s t : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}
variable {C Z : Finset (Sites d L)} {p o : List (Finset (Sites d L))}
    {σ : Roads d L → Bool} {a₀ : Token d L}
variable {s₀ : Sample d L} {f g : Sample d L → ℝ≥0∞}
variable {W W₁ W₂ : Pack d L}

def Tracks (O : Glow.Field d L → ℝ≥0∞) (H J : Glow.Field d L) (W : Pack d L) :=
  Carries O H W.1 ∧ J = W.2

theorem Tracks.add (e : Tracks O H J W₁) (g : Tracks O F G W₂) :
    Tracks O (H+F) (J+G) (W₁+W₂) := ⟨e.1.add g.1,congrArg₂ (·+·) e.2 g.2⟩

theorem Tracks.sub (e : Tracks O H J W₁) (g : Tracks O F G W₂) :
    Tracks O (H-F) (J-G) (W₁-W₂) := ⟨e.1.sub g.1,congrArg₂ (·-·) e.2 g.2⟩

theorem tracks_zero (O : Glow.Field d L → ℝ≥0∞) : Tracks O 0 0 0 :=
  ⟨carry_zero O,rfl⟩

theorem apart (f : a₀.Good k) (j : a₀.far A) : Disjoint a₀.core A := by
  refine disjoint_left.mpr fun x i t => ?_
  have h := (f.domain _ i).trans (outer_ge _)
  rw [Loop.reverse] at h
  have := j x t
  omega

theorem cores_split (h : Plan k A l) :
    Disjoint A (cores ∅ l) ∧ cores A l = A ∪ cores ∅ l := by
  constructor
  · refine disjoint_left.mpr fun x i t => ?_
    obtain e|⟨a,j,v⟩ := in_cores.mp t
    · simp at e
    exact disjoint_left.mp (apart (h.member a j).1 (h.member a j).2) v i
  ext x
  simp [in_cores]

def residue (W : Pack d L) (l : List (Token d L)) := W - piece (cores ∅ l) W

theorem split_null (h : Plan k Y (a₀::l)) :
    Disjoint a₀.core (cores ∅ l) :=
  (apart h.head.1 h.head.2).mono_right (by rw [(cores_split h.tail).2];exact subset_union_right)

theorem residue_left (h : Plan k Y (a₀::l)) (W : Pack d L) :
    residue W l = residue W (a₀::l) + piece a₀.core W := by
  rw [residue,residue,cores,piece_join (split_null h)]
  abel

theorem residue_right (h : Plan k Y (a₀::l)) (G : Glow.Field d L) (s : Sample d L) :
    residue (bundle G (act a₀.core s)) l =
      residue (bundle G s) (a₀::l) - piece a₀.core (bundle G s) := by
  rw [residue,piece_act (split_null h),act_bundle,residue,cores,piece_join (split_null h)]
  abel

end Flip
end HH
