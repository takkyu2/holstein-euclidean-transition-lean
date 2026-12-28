module

public import Holstein.GlowScreen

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

def flat (A : Finset (Roads d L)) : Submodule ℝ (Field d L) where
  carrier := {F | ∃ u : Sites d L → ℝ, ∀ e ∈ A, F e = grad u e}
  zero_mem' := ⟨fun _ => 0,fun e _ => by simp [grad_eval]⟩
  add_mem' := by
    rintro v w ⟨u,h⟩ ⟨t,g⟩
    refine ⟨u+t,fun e a => ?_⟩
    rw [PiLp.add_apply,h e a,g e a]
    simp only [grad_eval,Pi.add_apply];ring
  smul_mem' := by
    rintro r v ⟨u,h⟩
    exact ⟨r • u,fun e a => by simp [PiLp.smul_apply,h e a,grad_eval,mul_sub]⟩

theorem flat_le (g : A ⊆ B) : flat B ≤ flat A := by
  rintro _ ⟨u,e⟩
  exact ⟨u,fun _ h => e _ (g h)⟩

theorem pole_flat (A : Finset (Roads d L)) (y : Sites d L) : pole y ∈ flat A :=
  ⟨_,fun _ _ => rfl⟩

theorem flat_curl (u : F ∈ flat A) (i j : Fin d) (a : (x,i) ∈ A)
    (b : (x+Period.shift i,j) ∈ A) (c : (x,j) ∈ A) (t : (x+Period.shift j,i) ∈ A) :
    curl F x i j = 0 := by
  obtain ⟨w,h⟩ := u
  rw [curl,h _ a,h _ b,h _ c,h _ t]
  exact exact_zero w x i j

theorem crop (h : C ⊆ A) (g : C ⊆ B) (e : F ∈ flat A) : limitTo B F ∈ flat C := by
  obtain ⟨w,j⟩ := e
  exact ⟨w,fun i u => (val_on (g u)).trans (j _ (h u))⟩

end Glow
end HH
