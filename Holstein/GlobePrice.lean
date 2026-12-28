module

public import Holstein.GlobeChange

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

def Admits [NeZero L] (I : Submodule ℝ (Glow.Field d L)) (A : Finset (Roads d L)) :=
  ∀ F ∈ flat A, limitTo A F ∈ I

theorem Near.globalize (e : Near A U V) (p : Lip (spanOn A) U V s) (y : 0 ≤ s) :
    Lip ⊤ U V s := by
  intro x v _
  rw [e.localize]
  exact (p _ _ (mask_on _ _)).trans (mul_le_mul_of_nonneg_left (mask_cost _ _) y)

variable [NeZero L]

theorem Near.price (e : Near A U V) (p : Lip (I ⊓ flat A) U V s)
    (q : Admits I A) (r : Lip (spanOn A) U V t) (y : 0 ≤ s) (b : 0 ≤ t)
    (x v : Glow.Field d L) :
    |V (x+v)-U (x+v)-(V x-U x)| ≤ s*‖limitTo A v‖+t*‖cut (flat A) v‖ := by
  have f : Lip (flat A) U V s := by
    intro z w h
    rw [e.localize]
    exact (p _ _ ⟨q w h,crop (Subset.refl _) (Subset.refl _) h⟩).trans
      (mul_le_mul_of_nonneg_left (mask_cost _ _) y)
  have g : v-limitTo A v ∈ flat A := by
    refine ⟨fun _ => 0,fun i u => ?_⟩
    rw [off_iff.mp (rest_off A v) i u,grad_eval,sub_zero]
  have a : cut (flat A) v = cut (flat A) (limitTo A v) :=
    sub_eq_zero.mp (by rw [← cut_sub,cut_zero g])
  rw [e.localize,a]
  exact cut_charge f y (e.globalize r b) _ _

end Globe
end HH
