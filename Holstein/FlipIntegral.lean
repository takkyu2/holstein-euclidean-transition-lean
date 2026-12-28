module

public import Holstein.FlipTrack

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

def atom (k : ℝ) (U : Glow.Field d L → ℝ) (G : Glow.Field d L)
    (O : Glow.Field d L → ℝ≥0∞) (D : Glow.Field d L) (s : Sample d L) :=
  massAt k U O D (polar G s.2) s.1

theorem atom_zero (m : ¬ Legal s₀.1) (k : ℝ) (U : Glow.Field d L → ℝ)
    (G : Glow.Field d L) (O : Glow.Field d L → ℝ≥0∞) (D : Glow.Field d L) :
    atom k U G O D s₀ = 0 := by simp [atom,massAt,m]

def FitsList (O : Glow.Field d L → ℝ≥0∞) (W : Pack d L) (l : List (Token d L)) :=
  ∀ a ∈ l, Tracks O a.move a.wet (piece a.core W)

theorem integral (p : periodic O) (h : Plan k Y l)
    (r : FitsList O (bundle G s₀) l) (t : Tracks O H J (residue (bundle G s₀) l))
    (U : Glow.Field d L → ℝ) (D : Glow.Field d L) :
    orbit act (l.map Token.core) (atom k U G O D) s₀ = allWind k U O D l H J := by
  induction l generalizing s₀ H J with
  | nil =>
    simp only [residue,cores,piece_empty,sub_zero] at t
    rw [List.map_nil,orbit,atom,all_nil,t.2]
    exact mass_repr t.1 p _ _ _ _
  | cons a l ih =>
    have v := r _ List.mem_cons_self
    have u : FitsList O (bundle G s₀) l := fun _ i => r _ (List.mem_cons_of_mem _ i)
    have y : FitsList O (bundle G (act a.core s₀)) l := by
      intro c i
      have b : c.core ⊆ cores ∅ l := fun x e => in_cores.mpr (Or.inr ⟨c,i,e⟩)
      rw [piece_act ((split_null h).mono_right b)]
      exact u c i
    have m := t.add v
    rw [← residue_left h] at m
    have n := t.sub v
    rw [← residue_right h] at n
    rw [List.map_cons,orbit,ih h.tail u m,ih h.tail y n,all_cons,Fintype.sum_bool]
    simp only [Globe.turn,Bool.cond_true,Bool.cond_false,← sub_eq_add_neg]
    exact add_comm _ _

end Flip
end HH
