module

public import Holstein.GlobeDrift
public import Holstein.WaveParity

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
variable {N : ℕ} {b : Bool} [NeZero L]

section
omit [NeZero L]

def turn (F : Glow.Field d L) (b : Bool) := cond b (-F) F

theorem turn_mem (h : F ∈ I) (b : Bool) : turn F b ∈ I := by
  cases b
  · exact h
  exact I.neg_mem h

@[simp] theorem turn_norm (F : Glow.Field d L) (b : Bool) : ‖turn F b‖ = ‖F‖ := by
  cases b <;> simp [turn]

def offer (k : ℝ) (F G : Glow.Field d L) (U : Glow.Field d L → ℝ) (b : Bool) :=
  drift k (turn F b) (turn G b) U

end

def settle (l : List (Sites d L)) (k : ℝ) (F G : Glow.Field d L) (U : Glow.Field d L → ℝ) :=
  unite (fun b => restore (poles l) k (offer k F G U b))

theorem settle_even (t : Twin U U) (l : List (Sites d L)) (k : ℝ) (F G : Glow.Field d L) :
    Twin (settle l k F G U) (settle l k F G U) := by
  have a : (fun b => restore (poles l) k (offer k F G U b)) =
      fun b : Bool => cond b (restore (poles l) k (drift k (-F) (-G) U))
        (restore (poles l) k (drift k F G U)) := by funext b;cases b <;> rfl
  unfold settle
  rw [a]
  exact ((t.drift_of k F G).restore_of _ _).both

omit [NeZero L] in
theorem offer_lip (p : Profile I k m P U) (h : F ∈ I) (G : Glow.Field d L)
    (b c : Bool) : Lip I (offer k F G U b) (offer k F G U c) (12*k*(‖F‖+‖G‖)) := by
  have e (j : Bool) : Lip I U (offer k F G U j) (6*k*(‖F‖+‖G‖)) := by
    simpa only [turn_norm,offer] using p.drift_of (turn_mem h j) (turn G j)
  convert (e b).symm.trans (e c) using 1
  ring

end Globe
end HH
