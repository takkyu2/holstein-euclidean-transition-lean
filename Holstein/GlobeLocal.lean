module

public import Holstein.GlobeMask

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

def Separates (A : Finset (Roads d L)) (U : Glow.Field d L → ℝ) :=
  ∀ x, ∀ v ∈ spanOn Aᶜ, ∀ w ∈ spanOn A, rect U x v w = 0

def Near (A : Finset (Roads d L)) (U V : Glow.Field d L → ℝ) :=
  ∀ x, ∀ v ∈ spanOn Aᶜ, V (x+v)-U (x+v) = V x-U x

theorem Separates.swap (e : Separates A U) : Separates Aᶜ U := by
  intro x v h w g
  rw [compl_compl] at h
  rw [rect_sym,e _ _ g _ h]

theorem Near.extend (e : Near A U V) (t : A ⊆ B) : Near B U V :=
  fun _ _ h => e _ _ (span_in (compl_le_compl t) h)

theorem Near.trans (e : Near A U V) (f : Near A V W) : Near A U W := by
  intro x v h
  linarith only [e x v h,f x v h]

theorem Near.revert (e : Near A U V) : Near A V U := by
  intro x v h;linarith only [e x v h]

theorem Near.localize (e : Near A U V) (x F : Glow.Field d L) :
    V (x+F)-U (x+F) = V (x+limitTo A F)-U (x+limitTo A F) := by
  simpa only [add_assoc,add_sub_cancel] using e (x+limitTo A F) _ (rest_off A F)

theorem Near.keep (e : Near A U V) (s : Separates A U) : Separates A V := by
  intro x v h w g
  have t := e (x+w) v h
  simp only [add_right_comm x w v] at t
  have i := s x v h w g
  unfold rect at i ⊢
  linarith only [i,t,e x v h]

theorem Near.clean (e : Near A U V) (s : Separates B U) (h : A ⊆ B ∨ Disjoint A B) :
    Separates B V := by
  rcases h with t|t
  · exact (e.extend t).keep s
  simpa only [compl_compl] using ((e.extend (show A ⊆ Bᶜ from
    fun _ g => mem_compl.mpr (disjoint_left.mp t g))).keep s.swap).swap

end Globe
end HH
