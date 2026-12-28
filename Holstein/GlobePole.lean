module

public import Holstein.LoopSmooth
public import Holstein.WaveAdd

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Globe

open scoped ENNReal
open Period Z8 Wave Glow
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {l j o : List (Sites d L)} {u : Sites d L → ℝ} {F G : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {k m R₀ : ℝ}
variable {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}

def poles (l : List (Sites d L)) := l.map Glow.pole
def layer (l : List (Sites d L)) := space (poles l)

theorem grad_const (c : ℝ) :
    Glow.grad (fun _ : Sites d L => c) = 0 := by ext e;simp [grad_eval]

theorem grad_add (f g : Sites d L → ℝ) :
    Glow.grad (f+g) = Glow.grad f + Glow.grad g := by
  ext e; simp [grad_eval];ring

theorem grad_sub (f g : Sites d L → ℝ) :
    Glow.grad (f-g) = Glow.grad f - Glow.grad g := by
  ext e;simp [grad_eval];ring

theorem grad_smul (f : Sites d L → ℝ) (s : ℝ) :
    Glow.grad (s • f) = s • Glow.grad f := by
  ext e;simp [grad_eval,mul_sub]

theorem grad_uniq {f g : Sites d L → ℝ} (e : Glow.grad f = Glow.grad g) (h : f x = g x) :
    f = g := by
  exact Loop.pin (funext fun i => funext fun y => congrArg (fun F : Glow.Field d L => F (y,i)) e) h

def point (x : Sites d L) (y : Sites d L) : ℝ := if y=x then 1 else 0

theorem layer_mem (h : F ∈ layer l) :
    ∃ f, Glow.grad f = F ∧ ∀ x ∉ l, f x = 0 := by
  induction l generalizing F with
  | nil =>
    change F ∈ (⊥ : Submodule ℝ _) at h
    rw [Submodule.mem_bot] at h
    exact ⟨fun _ => 0,(grad_const 0).trans h.symm,fun _ _ => rfl⟩
  | cons x l ih =>
    obtain ⟨s,G,p,rfl⟩ := space_iff.mp (show F ∈ space (pole x :: poles l) from h)
    obtain ⟨f,r,t⟩ := ih p
    refine ⟨s • point x+f,?_,fun y j => ?_⟩
    · rw [grad_add,grad_smul,r];rfl
    simp only [List.mem_cons,not_or] at j
    simp [point,j.1,t y j.2]

end Globe
end HH
