module

public import Holstein.GlobeReunite
public import Holstein.WaveDriftBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Globe

open scoped ENNReal
open Period Z8 Wave Glow
variable {d L r R : ℕ} {a x y z : Sites d L} {i j k : Fin d}
variable {l j o : List (Sites d L)} {u : Sites d L → ℝ} {F G : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {k m R₀ : ℝ}
variable {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}
variable {A B C D : Finset (Roads d L)} {H : Glow.Field d L} {W : Glow.Field d L → ℝ}
    {s t δ : ℝ} {o' : List (Glow.Field d L)}
    {ι : Type} [Fintype ι] [Nonempty ι] {T : ι → Glow.Field d L → ℝ}

theorem Reserve.move (p : Reserve I k m P B δ U) (F G : Glow.Field d L) :
    Reserve I k m P B δ (drift k F G U) := by
  refine ⟨p.valid,p.err,p.allowance,p.strong,drift_lines p.lines _ _ _,?_,?_⟩
  · intro v x;rw [drift_chord];apply p.lo
  intro v x;rw [drift_chord];apply p.hi

theorem Separates.move (p : Separates A U) (k : ℝ) (F G : Glow.Field d L) :
    Separates A (drift k F G U) := by
  intro x v a w b
  rw [drift_rect,p _ _ a _ b]

theorem Separates.near (p : Separates A U) (k : ℝ) (f : F ∈ spanOn A) (g : G ∈ spanOn A) :
    Near A U (drift k F G U) := by
  intro x v a
  rw [← sub_eq_zero,drift_increment,p _ _ a _ f,off_inner g a,mul_zero,sub_zero]

theorem Separates.contained (p : Separates A U) (k : ℝ) (e : space o' ≤ spanOn A)
    {J : Glow.Field d L} (f : F ∈ spanOn A) (g : G ∈ spanOn A)
    (h : H ∈ spanOn A) (j : J ∈ spanOn A) :
    Glow.contained (drift k F G U) (drift k H J U) o' A := by
  intro v t
  have y := off_iff.mpr t
  exact ⟨fun _ _ b => p.move k F G _ v y _ (e b),
    fun x => ((p.near k f g).revert.trans (p.near k h j)) x v y⟩

end Globe
end HH
