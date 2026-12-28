module

public import Holstein.MeltPin

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Melt

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea
open Mode
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}
variable {i j : Roads d L} {r : List (Roads d L)}
    {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {r₀ : Roads d L → Mode} {R : Glow.Field d L → ℝ}

def cyclic (R : Glow.Field d L → ℝ) :=
  ∀ F u, R (F + Loop.lift u) = R F

def energy (τ : ℝ) (R : Glow.Field d L → ℝ) (p : Roads d L → Mode) (F : Glow.Field d L) :=
  R F + ∑ e, well τ (p e) (F e)

def centers (p : Roads d L → Mode) (G : Glow.Field d L) := vec fun i => choose (p i) (G i)

def marks (τ : ℝ) (p : Roads d L → Mode) (G : Glow.Field d L) := ∏ i, mark τ (p i) (G i)

def readings (R : Glow.Field d L → ℝ) (O : Glow.Field d L → ℝ≥0∞) (F : Glow.Field d L) :=
  O F * Rail.pos (-R F)

def forms (τ : ℝ) (p : Roads d L → Mode) (G F : Glow.Field d L) :=
  ∏ i, sample τ (p i) (F i) (G i)

def blend (τ : ℝ) (p : Roads d L → Mode) (F : Glow.Field d L) :=
  ∏ i, mixed τ (p i) (F i)

omit [NeZero L] in
theorem energy_cont (ht : 0 < τ) (c : Continuous R) (p : Roads d L → Mode) :
    Continuous (energy τ R p) := by
  apply c.add
  exact continuous_finsetSum _ (fun i _ => (well_cont ht _).comp (by fun_prop))

omit [NeZero L] in
theorem marks_meas (τ : ℝ) (p : Roads d L → Mode) :
    Measurable (marks τ p) := by
  exact Finset.measurable_prod _ (fun i _ => (mark_meas τ _).comp
    (show Continuous fun G : Glow.Field d L => G i by fun_prop).measurable)

omit [NeZero L] in
theorem index_value (F : Glow.Field d L) (w : Roads d L → ℤ) (i : Roads d L) :
    (F+Loop.lift (index d L w)) i = F i - Arc.step (w i) := by
  change F i + Arc.step (-w i) = _
  simp [Arc.step,sub_eq_add_neg]

omit [NeZero L] in
theorem polar_value (p : Roads d L → Mode) (G : Glow.Field d L)
    (σ : Roads d L → Bool) (i : Roads d L) :
    polar (centers p G) σ i = shade (p i) (σ i) (G i) := rfl

end Melt
end HH
