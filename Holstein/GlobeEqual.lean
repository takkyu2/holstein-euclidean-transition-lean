module

public import Holstein.GlobePatch

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Globe

open scoped ENNReal
open Period Z8 Wave Glow
variable {d L r R : ℕ} {x y z : Sites d L}
variable {l j o : List (Sites d L)} {u : Sites d L → ℝ} {F G : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {k m R₀ : ℝ}
variable {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}
variable {A B C D : Finset (Roads d L)} {H : Glow.Field d L} {W : Glow.Field d L → ℝ}
    {s t δ : ℝ} {o' : List (Glow.Field d L)}
    {ι : Type} [Fintype ι] [Nonempty ι] {T : ι → Glow.Field d L → ℝ}
variable {N : ℕ} {b : Bool} [NeZero L]

variable (a : Patch A l F G U) (p : Reserve I k m P B δ U) (h : flat univ ≤ I)
include a p h

theorem Patch.integral (q : Elastic U k R₀) (y : 0 ≤ R₀) {O : Glow.Field d L → ℝ≥0∞}
    (s : Continuous O) (c : Blind (layer l) O) (f : ∀ x, O x ≠ ⊤) :
    observe (settle l k F G U) O = fun x => ∑ b, observe (offer k F G U b) O x := by
  have u : 0 ≤ k := by linarith only [p.err,p.allowance,p.strong]
  have e (b : Bool) : Elastic (offer k F G U b) k (R₀+k*(‖F‖+‖G‖)) := by
    have r := Lip.drift_of (I:=⊤) (U:=U) (R:=R₀) (k:=k) q u (turn F b) (turn G b)
    simp only [turn_norm] at r
    exact r
  have t : 0 ≤ R₀+k*(‖F‖+‖G‖) := by positivity
  obtain ⟨z,j⟩ := a.miss
  have r (b : Bool) : observe (restore (poles l) k (offer k F G U b)) O =
      observe (offer k F G U b) O :=
    observe_restore (p.move (turn F b) (turn G b)).profile (e b) t ((layer_le l _).trans h) a.nd j s c f
  have m (b : Bool) := ((e b).restore_of t (a.ready p h b)).cont
  unfold settle observe
  rw [test_unite _ m s]
  funext x
  exact sum_congr rfl fun b _ => congrFun (r b) x

end Globe
end HH
