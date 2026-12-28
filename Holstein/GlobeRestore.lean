module

public import Holstein.GlobePin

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

def observe (U : Glow.Field d L → ℝ) (A : Glow.Field d L → ℝ≥0∞) :=
  test (poles (roots 0)) U A

theorem observe_at (z : Sites d L) {A : Glow.Field d L → ℝ≥0∞} (c : Continuous U)
    (s : Continuous A) : observe U A = test (poles (roots z)) U A :=
  root_free 0 z (plain_meas c s)

theorem observe_restore (p : Profile I k m P U) (e : Elastic U k R₀) (y : 0 ≤ R₀)
    (a : layer l ≤ I) (b : l.Nodup) (t : z ∉ l) {A : Glow.Field d L → ℝ≥0∞}
    (s : Continuous A) (c : Blind (layer l) A) (f : ∀ x, A x ≠ ⊤) :
    observe (restore (poles l) k U) A = observe U A := by
  have r := proper b t
  obtain ⟨j,h⟩ := last_sites t b
  rw [observe_at z (e.restore_of y (((p.rigid a).law le_rfl r).1)).cont s,observe_at z e.cont s]
  exact restore_test p e y h a r s c f

end Globe
end HH
