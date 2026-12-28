module

public import Holstein.MeltWash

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

section
omit [NeZero L]

theorem slip_reduce (h : 0 < τ) (I T : Finset (Roads d L)) (C : Finset (Sites d L))
    (i : Roads d L) (x : ℝ) :
    slip τ (release I T C i) x ≤ slip τ (optionAt I T ∅ i) x := by
  by_cases u : i ∈ I
  · by_cases r : i.1 ∈ C <;> simp [release,optionAt,u,r,slip,well,extra]
  by_cases w : i ∈ T
  · by_cases a : i.1 ∈ C
    · simp [release,optionAt,u,w,a,foot,slip,well,extra,quad]
      linarith only [(Arc.solid_size h x).2]
    simp [release,optionAt,foot,u,w,a]
  simp [release,optionAt,u,w]

theorem slip_offset (h : 0 < τ) (r : Mode) (x y : ℝ) (g : r = dry → y = 0) :
    slip τ r (x-y) - slip τ r x ≤ Arc.length * |y| := by
  by_cases t : r = dry
  · simp [g t]
  have e := (le_abs_self _).trans (extra_lip h r (x-y) x)
  simpa [slip,well,t] using e

theorem slip_lower (h : 0 < τ) (I T : Finset (Roads d L)) (C : Finset (Sites d L))
    (X G : Glow.Field d L) (σ : Roads d L → Bool) (i : Roads d L) :
    let W := coreField C (centers (optionAt I T ∅) G) σ
    slip τ (release I T C i) ((X-W) i) - slip τ (optionAt I T ∅ i) (X i) ≤
      Arc.length * |W i| := by
  intro W
  refine (sub_le_sub (slip_reduce h I T C i ((X-W) i)) le_rfl).trans ?_
  apply slip_offset h _ (X i) (W i)
  intro t
  simp [W,coreField,limitTo,vec_eval,polar,centers,t,choose]

end

end Melt
end HH
