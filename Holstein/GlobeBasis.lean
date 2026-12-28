module

public import Holstein.GlobePole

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

theorem layer_in (t : ∀ x ∉ l, u x = 0) : Glow.grad u ∈ layer l := by
  induction l generalizing u with
  | nil =>
    rw [show u = fun _ => 0 from funext fun x => t x (by simp),grad_const]
    exact Submodule.zero_mem _
  | cons x l ih =>
    let f := u-u x • point x
    have e : ∀ y ∉ l, f y = 0 := by
      intro y v
      by_cases h : y=x
      · subst y;simp [f,point]
      simp [f,t y (by simp [h,v]),point,h]
    have j : u x • pole x + Glow.grad f = Glow.grad u := by
      unfold f
      rw [grad_sub,grad_smul,show Glow.grad (point x) = pole x from rfl]
      abel
    exact space_iff.mpr ⟨u x,_,ih e,j⟩

theorem pole_in (h : x ∈ l) : pole x ∈ layer l := by
  apply layer_in (u:=point x)
  intro y e
  simp [point,show y≠x from fun p => e (p.symm ▸ h)]

theorem proper (w : l.Nodup) (t : z ∉ l) : basis (poles l) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.nodup_cons] at w
    simp only [List.mem_cons,not_or] at t
    refine ⟨fun m => ?_,ih w.2 t.2⟩
    obtain ⟨f,e,h⟩ := layer_mem (show pole x ∈ layer l from m)
    have y := grad_uniq (g:=point x) (x:=z) e (by simp [point,t.1,h z t.2])
    have j := h x w.1
    simp [y,point] at j

theorem layer_le (l : List (Sites d L)) (A : Finset (Roads d L)) : layer l ≤ flat A := by
  intro F h
  obtain ⟨f,e,_⟩ := layer_mem h
  exact ⟨f,fun i _ => congrArg (fun v : Glow.Field d L => v i) e.symm⟩

end Globe
end HH
