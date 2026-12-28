module

public import Holstein.GlowShells

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Glow

open Period Z8 Wave
variable {d L R r : ℕ} [NeZero L] {x y z : Sites d L} {i j : Fin d}
variable {F : Field d L}
variable {I J : Submodule ℝ (Field d L)} {l m : List (Field d L)}
    {U V : Field d L → ℝ} {A : Finset (Roads d L)}
variable {B C : Finset (Roads d L)} {p : ℝ}
variable {Γ : Submodule ℝ (Field d L)} {N : ℕ}

inductive Shells (Γ : Submodule ℝ (Field d L)) (U V : Field d L → ℝ) :
    ℕ → Finset (Roads d L) → List (Field d L) → Prop
  | start : Shells Γ U V 0 ∅ []
  | step {n : ℕ} {z : Sites d L} {r : ℕ}
      {A B C : Finset (Roads d L)} {l m : List (Field d L)}
      (previous : Shells Γ U V n C m)
      (width : 1 ≤ r) (size : 4*(zoom*r+1)<L)
      (expand : C ⊆ A) (near : A ⊆ box z r)
      (wide : Buffer z r (l++m) B) (ok : preserves Γ A)
      (locality : contained U V m A) :
      Shells Γ U V (n+1) B (l++m)

theorem empty_flat : flat (∅ : Finset (Roads d L)) = ⊤ := by
  rw [eq_top_iff]
  exact fun _ _ => ⟨fun _ => 0,by simp⟩

theorem from_shells (a : 1 ≤ d) (b : d ≤ 3) (s : Shells Γ U V N A l) :
    Layers U V Γ N (Γ ⊓ flat A) l := by
  induction s with
  | start =>
    rw [empty_flat,inf_top_eq]
    exact Layers.nil
  | step _ w t y h g p f ih =>
    exact Layers.step ih (inf_le_inf_left _ (flat_le (y.trans (cover_inside h g))))
      (guard a b t w h g y p f)

theorem remove_inf (t : flat A ≤ Γ) : Γ ⊓ flat A = flat A := inf_eq_right.mpr t

end Glow
end HH
